import Codd
import Codd.Driver.Sqlite

namespace Tests.SqliteIntegrationTests

open Codd.Core Codd.Dialect Codd.Sql Codd.Sql.Macro Codd.Codec Codd.Repo Codd.Driver.Sqlite
open scoped Codd.Sql

def_table SqUsers (dialect := Sqlite) (sql := "users") where
  id    : .integer @sql("id")    @pk @generated
  name  : .text    @sql("name")
  email : .text    @sql("email") @unique

def_table SqOrders (dialect := Sqlite) (sql := "orders") where
  id     : .integer @sql("id")      @pk @generated
  userId : .integer @sql("user_id") @fk("users.id")
  total  : .integer @sql("total")

def_table SqEvents (dialect := Sqlite) (sql := "events") where
  id      : .integer @sql("id")      @pk @generated
  payload : .json    @sql("payload")

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw <| IO.userError s!"[FAIL] {label}"

private def seedData : RepoM SqliteConn (Int × Int) := do
  let rAlice ← Repo.insertReturning
    (insertInto SqUsers [assign SqUsers.name "Alice", assign SqUsers.email "alice@example.com"]
      (returningCols := [SqUsers.id, SqUsers.email]))
  let some (aliceId, aliceEmailRaw, _) := rAlice[0]?
    | throw (.driverError "missing Alice RETURNING row")
  let _ ← match Email.mk? aliceEmailRaw with
    | .ok e    => pure e
    | .error m => throw (.decodeError { column := "email", message := m })

  let rBob ← Repo.insertReturning
    (insertInto SqUsers [assign SqUsers.name "Bob", assign SqUsers.email "bob@example.com"]
      (returningCols := [SqUsers.id]))
  let some (bobId, _) := rBob[0]?
    | throw (.driverError "missing Bob RETURNING row")

  let _ ← Repo.insertOne (insertInto SqOrders [assign SqOrders.userId aliceId, assign SqOrders.total (250 : Int)])
  let _ ← Repo.insertOne (insertInto SqOrders [assign SqOrders.userId aliceId, assign SqOrders.total (400 : Int)])
  let _ ← Repo.insertOne (insertInto SqOrders [assign SqOrders.userId bobId,   assign SqOrders.total (50 : Int)])
  let _ ← Repo.insertOne (insertInto SqEvents [assign SqEvents.payload "{\"kind\":\"checkout\",\"amount\":42}"])
  let _ ← Repo.insertOne (insertInto SqEvents [assign SqEvents.payload "{\"other\":1}"])
  pure (aliceId, bobId)

private def queryJoinAndGroup : RepoM SqliteConn (Array (String × Option Int) × Nat × Int × Option Int) := do
  let joinQ :=
    fromAs SqUsers "u"
      |>.leftJoin SqOrders "o" (fun s => (s.col "u" SqUsers .id .== s.col "o" SqOrders .userId).orFalse)
      |>.select [colRef "u" SqUsers.name, colRef "o" SqOrders.total]
      |>.where_ (fun s => (s.col "o" SqOrders .total .> 100).orFalse)
      |>.orderBy (fun s => [(s.col "o" SqOrders .total).asc])
  let joined ← Repo.fetchAs (fun (name, totalOpt, _) => (name, totalOpt)) joinQ

  let grpQ :=
    SqOrders.query
      |>.groupByCols [.userId]
      |>.select [
        aggKey (ColRef.ofSingle SqOrders.userId),
        aggCountAll,
        aggSum (SqOrders.col .total)
      ]
      |>.having (.gt .countAll 1)
  let grouped ← Repo.fetchGroupedRows grpQ
  let some (_, grpCnt, grpSum, _) := grouped[0]?
    | throw (DbError.driverError "missing grouped row")
  pure (joined, grouped.size, grpCnt, grpSum)

private def queryWindowAndJson : RepoM SqliteConn (Nat × Nat × Option String) := do
  let winQ :=
    SqOrders.query
      |>.selectExprs [
        selectExpr (SqOrders.col .total),
        selectWin
          (.rowNumber (ok := by codd_feature)
            { partitionBy := [ColRef.ofSingle SqOrders.userId]
              orderBy := [(SqOrders.col .total).desc] })
      ]
      |>.orderBy (fun o => [(o .total).desc])
  let winRows ← Repo.fetchExprRows winQ

  let jsonQ :=
    SqEvents.query
      |>.selectExprs [
        selectExpr (.jsonValue (ok := by codd_feature) (SqEvents.col .payload) "$.kind")
      ]
      |>.where_ (fun e => .jsonExists (ok := by codd_feature) (e .payload) "$.kind")
  let jsonRows ← Repo.fetchExprRows jsonQ
  let some (kindOpt, _) := jsonRows[0]?
    | throw (DbError.driverError "missing JSON row")
  pure (winRows.size, jsonRows.size, kindOpt)

private def testSavepoints (conn : SqliteConn) : RepoM SqliteConn Nat := do
  Repo.withTransaction do
    let _ ← Repo.insertOne (insertInto SqUsers [assign SqUsers.name "Carol", assign SqUsers.email "carol@example.com"])
    let spRes ← (Repo.withSavepoint "bad_insert" do
      let _ ← Repo.insertOne (insertInto SqUsers [assign SqUsers.name "Temp", assign SqUsers.email "temp@example.com"])
      throw (.driverError "intentional savepoint abort") : RepoM SqliteConn Unit).run conn |>.run
    match spRes with
    | .error _ => pure ()
    | .ok ()   => throw (.driverError "expected savepoint error")
  let allUsers ← Repo.fetchRows (SELECT id, name FROM SqUsers)
  pure allUsers.size

def run : IO Unit := do
  let conn ← match ← openDb ":memory:" with
    | .ok c    => pure c
    | .error e => throw <| IO.userError s!"openDb failed: {e}"

  -- 1. Create schema
  for ddl in [
    "CREATE TABLE users (id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT NOT NULL, email TEXT NOT NULL UNIQUE);",
    "CREATE TABLE orders (id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER NOT NULL REFERENCES users(id), total INTEGER NOT NULL);",
    "CREATE TABLE events (id INTEGER PRIMARY KEY AUTOINCREMENT, payload TEXT NOT NULL);"
  ] do
    match ← execSql conn ddl with
    | .ok _    => pure ()
    | .error e => throw <| IO.userError s!"DDL failed: {e}"

  -- 2. Live schema-drift check via PRAGMA table_info
  match ← tableInfo conn "users" with
  | .error e => throw <| IO.userError s!"tableInfo failed: {e}"
  | .ok liveCols =>
    let drifts := Schema.diffColumns SqUsers liveCols
    assertTrue s!"zero schema drift on users (got {repr drifts})" drifts.isEmpty

  -- 3. Seed & query
  match ← Repo.run conn seedData with
  | .error e => throw <| IO.userError s!"seedData failed: {e}"
  | .ok _    => pure ()

  match ← Repo.run conn queryJoinAndGroup with
  | .error e => throw <| IO.userError s!"queryJoinAndGroup failed: {e}"
  | .ok (joined, grpSize, cnt, sumOpt) =>
    assertTrue s!"LEFT JOIN count == 2 (got {joined.size})" (joined.size == 2)
    assertTrue s!"LEFT JOIN first row == (Alice, some 250) (got {repr joined[0]?})" (joined[0]? == some ("Alice", some (250 : Int)))
    assertTrue s!"GROUP BY HAVING count == 1 (got {grpSize})" (grpSize == 1)
    assertTrue s!"GROUP BY sum == some 650 (got {repr sumOpt}, cnt={cnt})" (cnt == (2 : Int) && sumOpt == some (650 : Int))

  match ← Repo.run conn queryWindowAndJson with
  | .error e => throw <| IO.userError s!"queryWindowAndJson failed: {e}"
  | .ok (winSize, jsonSize, kindOpt) =>
    assertTrue s!"Window rows == 3 (got {winSize})" (winSize == 3)
    assertTrue s!"JSON_EXISTS + JSON_VALUE rows == 1 (got {jsonSize})" (jsonSize == 1)
    assertTrue s!"JSON_VALUE == some checkout (got {repr kindOpt})" (kindOpt == some "checkout")

  match ← Repo.run conn (testSavepoints conn) with
  | .error e => throw <| IO.userError s!"testSavepoints failed: {e}"
  | .ok userCount =>
    assertTrue s!"Savepoint rollback kept Carol & dropped Temp (userCount={userCount})" (userCount == 3)

  -- 4. Structured DbError.uniqueViolation mapping
  let dupRes ← Repo.run conn do
    Repo.insertOne (insertInto SqUsers [assign SqUsers.name "Dup", assign SqUsers.email "alice@example.com"])
  match dupRes with
  | .error (.uniqueViolation _ _) => pure ()
  | other => throw <| IO.userError s!"expected DbError.uniqueViolation, got {repr other}"

  closeRaw conn
  IO.println "  [PASS] SqliteIntegrationTests (9/9 live :memory: checks)"

end Tests.SqliteIntegrationTests
