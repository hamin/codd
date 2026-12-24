import Codd

namespace Tests.SqlRenderTests

open Codd.Core Codd.Dialect Codd.Sql Codd.Sql.Macro Codd.Codec Codd.Repo
open scoped Codd.Sql

def_table PgUsers (dialect := Postgres) (sql := "users") where
  id        : .int8 @sql("id")         @pk @generated
  name      : .text @sql("name")
  email     : .text @sql("email")      @nullable @unique
  managerId : .int8 @sql("manager_id") @nullable @fk("users.id")
  active    : .bool @sql("active")     @default

def_table PgOrders (dialect := Postgres) (sql := "orders") where
  id     : .int8 @sql("id")      @pk @generated
  userId : .int8 @sql("user_id") @fk("users.id")
  total  : .int8 @sql("total")

def_table PgPayments (dialect := Postgres) (sql := "payments") where
  id      : .int8 @sql("id")       @pk @generated
  orderId : .int8 @sql("order_id") @fk("orders.id")
  method  : .text @sql("method")
  settled : .bool @sql("settled")

private def assertEq (label expected actual : String) : IO Unit := do
  if expected != actual then
    throw <| IO.userError s!"[FAIL] {label}\n  expected: {expected}\n  actual:   {actual}"

def run : IO Unit := do
  -- 1. Macro + bidirectional $(...) splicing
  let minIdExpr : Expr Postgres (Scope.single PgUsers) ⟨.int8, false⟩ := litInt 10
  let q1 :=
    (SELECT id, name FROM PgUsers WHERE id > $(minIdExpr) AND active = bool(true) LIMIT 5)
  let r1 := toSql q1
  assertEq "Postgres macro SELECT"
    "SELECT \"id\", \"name\" FROM \"users\" WHERE ((\"id\" > $1) AND (\"active\" = $2)) LIMIT 5"
    r1.sql
  if r1.params.size != 2 then
    throw <| IO.userError s!"expected 2 params, got {r1.params.size}"

  -- 2. Single-table Drizzle-style fluent query with direct literals & infix operators
  let qFluent :=
    PgUsers.query
      |>.selectCols [.id, .name]
      |>.where_ (fun u => (u .id .> 10) .&& (u .active .== true))
      |>.orderBy (fun u => [(u .id).descNullsLast])
      |>.limit 5
  assertEq "Single-table Drizzle fluent SELECT"
    "SELECT \"id\", \"name\" FROM \"users\" WHERE ((\"id\" > $1) AND (\"active\" = $2)) ORDER BY \"id\" DESC NULLS LAST LIMIT 5"
    (toSql qFluent).sql

  -- 3. Three-table LEFT JOIN chain (ZERO manual scope abbrevs!)
  let ledgerQ :=
    fromAs PgUsers "u"
      |>.leftJoin PgOrders   "o" (fun s => (s.col "u" PgUsers  .id .== s.col "o" PgOrders   .userId).orFalse)
      |>.leftJoin PgPayments "p" (fun s => (s.col "o" PgOrders .id .== s.col "p" PgPayments .orderId).orFalse)
      |>.select [colRef "u" PgUsers.name, colRef "o" PgOrders.total, colRef "p" PgPayments.method]
      |>.where_ (fun s => (s.col "o" PgOrders .total .> 100).orFalse)
      |>.orderBy (fun s => [(s.col "o" PgOrders .total).descNullsLast])
  assertEq "3-table aliased LEFT JOIN"
    "SELECT \"u\".\"name\", \"o\".\"total\", \"p\".\"method\" FROM \"users\" AS \"u\" LEFT JOIN \"orders\" AS \"o\" ON COALESCE((\"u\".\"id\" = \"o\".\"user_id\"), $1) LEFT JOIN \"payments\" AS \"p\" ON COALESCE((\"o\".\"id\" = \"p\".\"order_id\"), $2) WHERE COALESCE((\"o\".\"total\" > $3), $4) ORDER BY \"o\".\"total\" DESC NULLS LAST"
    (toSql ledgerQ).sql

  -- 4. Self-join (Users AS emp LEFT JOIN Users AS mgr)
  let orgQ :=
    fromAs PgUsers "emp"
      |>.leftJoin PgUsers "mgr" (fun s => (s.col "emp" PgUsers .managerId .== s.col "mgr" PgUsers .id).orFalse)
      |>.select [colRef "emp" PgUsers.name, colRef "mgr" PgUsers.name]
  assertEq "Self-join"
    "SELECT \"emp\".\"name\", \"mgr\".\"name\" FROM \"users\" AS \"emp\" LEFT JOIN \"users\" AS \"mgr\" ON COALESCE((\"emp\".\"manager_id\" = \"mgr\".\"id\"), $1)"
    (toSql orgQ).sql

  -- 5. GROUP BY + HAVING
  let grpQ :=
    PgOrders.query
      |>.groupByCols [.userId]
      |>.select [
        aggKey (ColRef.ofSingle PgOrders.userId),
        aggCountAll (alias := some "order_count"),
        aggSum (PgOrders.col .total) (alias := some "total_spend")
      ]
      |>.having (.gt .countAll 2)
  assertEq "GROUP BY + HAVING"
    "SELECT \"user_id\", COUNT(*) AS \"order_count\", SUM(\"total\") AS \"total_spend\" FROM \"orders\" GROUP BY \"user_id\" HAVING (COUNT(*) > $1)"
    (groupedToSql grpQ).sql

  -- 6. INSERT ... RETURNING (capability-gated)
  let insQ := insertInto PgUsers [assign PgUsers.name "Alice"] (returningCols := [PgUsers.id])
  assertEq "INSERT RETURNING"
    "INSERT INTO \"users\" (\"name\") VALUES ($1) RETURNING \"id\""
    (insertToSql insQ).sql

  -- 7. MockDriver + Repo.withTransaction + savepoints
  let mock ← MockConn.create Postgres
  let res ← Repo.run mock do
    Repo.withTransaction do
      let _ ← Repo.insertOne (insertInto PgUsers [assign PgUsers.name "Bob"])
      Repo.withSavepoint "sp1" do
        let _ ← Repo.deleteWhere (DELETE FROM PgUsers WHERE id = int(99))
      pure ()
  match res with
  | .error e => throw <| IO.userError s!"MockDriver tx failed: {e}"
  | .ok () =>
    let evs ← mock.getEvents
    if evs.size != 6 then
      throw <| IO.userError s!"expected 6 mock events (begin, exec, sp, exec, relSp, commit), got {evs.size}"

  -- 8. Schema JSON export
  let schemaJson := Schema.toJson PgUsers
  if (schemaJson.splitOn "\"table\":\"users\"").length ≤ 1 then
    throw <| IO.userError s!"unexpected schema JSON: {schemaJson}"

  IO.println "  [PASS] SqlRenderTests (8/8)"

end Tests.SqlRenderTests
