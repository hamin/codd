# Codd — Design Document & Starter Implementation (Lean 4)

**Codd** is a modular, dependently typed SQL query builder and application data layer for Lean 4. It eliminates stringly-typed column references using closed per-table column sum types, enforces query legality in `Prop` (erased at runtime), pairs a fluent method-chaining API with composable SQL macros, and isolates optional domain codecs, repositories, and database drivers into independently consumable Lake libraries.

---

## 1. Design Goals & Core Invariants

1. **Zero string column names in user code:** Every table defines a closed `inductive` column type with `DecidableEq`. Wire strings (`"user_id"`, `"order_id"`) live solely inside rendering metadata (`colSql`), never in query expressions or projections.
2. **Compile-time legality in erased `Prop`:**
   - Non-empty projections (`cols ≠ []`) and duplicate-free projections (`cols.Nodup`).
   - Strict type agreement on comparisons and operators, plus explicit three-valued SQL `NULL` propagation (`nullable : Bool`) across `LEFT JOIN` and comparisons (`coalesce` / `isNotNull` required before `WHERE` or `HAVING`).
   - `GROUP BY` soundness: bare columns in grouped projections and `HAVING` require a proof `c ∈ keys`, and aggregates like `sum` require `(t.colTy c).base = .int`.
3. **Dual composable surfaces over one AST:** A fluent *PyDep*-style API (`from_`, `.select`, `.«where»`, `.leftJoin`, `.groupBy`, `.having`) and a SQL macro layer (`SELECT ... FROM ...`, `SQL_EXPR(...)`) share the exact same underlying AST and support bidirectional splicing (`$(...)`).
4. **Dialect-agnostic core with extensible types:** Database engines (`Postgres`, `Sqlite`, etc.) and user-defined database types plug in through a `Dialect` structure rather than hardcoding column types or placeholder syntax.
5. **Opt-in layered modularity:** Bottom-up dependencies allow downstream projects to depend solely on `Codd.Core` + `Codd.Sql` as a pure SQL builder without pulling in codecs, `Repo`, `IO`, or C database bindings.

---

## 2. Package Architecture & Independent Consumption

Dependencies flow strictly downward with zero cycles:

| Library target | Depends on | Responsibility |
| --- | --- | --- |
| `Codd.Core` | *(none)* | `Dialect`, `ColTy`, `Table`, `Expr`, `AggExpr`, `Query`, `GroupedQuery`, `Row`, `AggRow`, and erased `Prop` proofs. Pure, zero `IO`. |
| `Codd.Sql` | `Codd.Core` | Parameterized SQL renderer (`toSql`, `groupedToSql`, `SqlParam` / `:pN` IR), fluent combinators, and SQL macros with `$(...)` splicing. |
| `Codd.Codec` | `Codd.Core` | Domain record mappings, refined domain types (`PositiveCents`, `Email`), `PatchField`, and validated row decoders. |
| `Codd.Repo` | `Codd.Sql`, `Codd.Codec` | `def_table` convenience generator, `findById`, `list`, `insertOne`, `updateWhere`, `deleteWhere`, and structured `DbError`. |
| `Codd.Driver.Postgres` | `Codd.Sql` | Wire binding adapter (`$N` placeholders + type OIDs), pools, transactions, and savepoints. |
| `Codd.Driver.Sqlite` | `Codd.Sql` | Wire binding adapter (`?` placeholders), pools, transactions, and savepoints. |
| `Codd` *(umbrella)* | all above | Convenience re-export for full-stack application projects. |

### Consumption Profiles

- **Pure SQL builder only:** Import `Codd.Core` and `Codd.Sql` to produce `(sql, params)` with no `IO`, domain models, or C bindings.
- **Custom app layer + driver:** Import `Codd.Core`, `Codd.Sql`, and one driver (`Codd.Driver.Postgres` or `Codd.Driver.Sqlite`) and map decoded rows with custom application code.
- **Full application stack:** Import `Codd` for `def_table`, refined codecs, `Repo`, and managed transactions.

### Starter `lakefile.toml`

```toml
name = "codd"
version = "0.1.0"
defaultTargets = ["Codd"]

[[lean_lib]]
name = "Codd.Core"
roots = ["Codd.Core"]

[[lean_lib]]
name = "Codd.Sql"
roots = ["Codd.Sql"]

[[lean_lib]]
name = "Codd.Codec"
roots = ["Codd.Codec"]

[[lean_lib]]
name = "Codd.Repo"
roots = ["Codd.Repo"]

[[lean_lib]]
name = "Codd.Driver.Postgres"
roots = ["Codd.Driver.Postgres"]

[[lean_lib]]
name = "Codd.Driver.Sqlite"
roots = ["Codd.Driver.Sqlite"]

[[lean_lib]]
name = "Codd"
roots = ["Codd"]
```

---

## 3. Dialect Abstraction (Built-In & User Custom Types)

To support PostgreSQL, SQLite, and custom user-defined database types (`ENUM`, `DOMAIN`, composites) in the production architecture, parameterize `Table`, `ColTy`, and `Expr` by a `Dialect` record:

```lean
structure Dialect where
  Ty           : Type
  decEqTy      : DecidableEq Ty
  Wire         : Type                     -- driver's bound value / cell type
  toLean       : Ty → Type
  typeSql      : Ty → String              -- DDL / CAST target (e.g. "timestamptz", "uuid")
  placeholder  : Nat → String             -- Postgres: s!"${n}", SQLite: "?"
  quoteIdent   : String → String          -- Postgres/SQLite: "..." vs MySQL: `...`
  encode       : (ty : Ty) → toLean ty → Wire
  decode       : (ty : Ty) → Wire → Except String (toLean ty)
  hasReturning : Bool := false
  hasFullJoin  : Bool := false
```

- **Custom user types:** Extend a built-in dialect's `Ty` via `Sum PgTy MyCustomTy` and implement `toLean`, `typeSql`, `encode`, and `decode` for `MyCustomTy`.
- **Capability gating:** Gate dialect-specific syntax (such as `RETURNING` or `FULL OUTER JOIN`) with compile-time obligations like `(ok : d.hasReturning = true := by decide)`.
- **Operator typeclasses:** Replace hardcoded base-type checks with dialect-indexed typeclasses (`SqlOrd d ty`, `SqlNumeric d ty`, `SqlLike d ty`) so `<` applies to `timestamptz` and `numeric`, `LIKE` applies to text types, and JSON operators apply only to `jsonb`.

---

## 4. Starter Implementation (`Codd.Core` + `Codd.Sql` + End-to-End Example)

The runnable single-file starter below uses the compact `BaseTy` (`int | text | bool`) specialization so you can compile and `#eval` immediately before refactoring onto `Dialect`.

```lean
import Lean

/-! ## 1. Core Types, Tables (`Users`, `Orders`, `Payments`), and `leftJoin` -/

inductive BaseTy where
  | int | text | bool
  deriving DecidableEq, Repr

structure ColTy where
  base     : BaseTy
  nullable : Bool := false
  deriving DecidableEq, Repr

def BaseTy.toType : BaseTy → Type
  | .int  => Int
  | .text => String
  | .bool => Bool

def ColTy.toType (ct : ColTy) : Type :=
  if ct.nullable then Option ct.base.toType else ct.base.toType

def ColTy.makeNullable (ct : ColTy) : ColTy :=
  { ct with nullable := true }

structure Table where
  name   : String
  Col    : Type
  decEq  : DecidableEq Col
  colTy  : Col → ColTy
  colSql : Col → String

attribute [instance] Table.decEq

-- Table 1: Users
inductive UserCol where | id | name | active
  deriving DecidableEq, Repr

def Users : Table where
  name   := "users"
  Col    := UserCol
  decEq  := inferInstance
  colTy  := fun
    | .id     => { base := .int }
    | .name   => { base := .text }
    | .active => { base := .bool }
  colSql := fun
    | .id     => "id"
    | .name   => "name"
    | .active => "active"

namespace Users
  def id     : UserCol := .id
  def name   : UserCol := .name
  def active : UserCol := .active
end Users

-- Table 2: Orders
inductive OrderCol where | id | userId | total
  deriving DecidableEq, Repr

def Orders : Table where
  name   := "orders"
  Col    := OrderCol
  decEq  := inferInstance
  colTy  := fun
    | .id     => { base := .int }
    | .userId => { base := .int }
    | .total  => { base := .int }
  colSql := fun
    | .id     => "id"
    | .userId => "user_id"
    | .total  => "total"

namespace Orders
  def id     : OrderCol := .id
  def userId : OrderCol := .userId
  def total  : OrderCol := .total
end Orders

-- Table 3: Payments
inductive PaymentCol where | id | orderId | method | settled
  deriving DecidableEq, Repr

def Payments : Table where
  name   := "payments"
  Col    := PaymentCol
  decEq  := inferInstance
  colTy  := fun
    | .id      => { base := .int }
    | .orderId => { base := .int }
    | .method  => { base := .text }
    | .settled => { base := .bool }
  colSql := fun
    | .id      => "id"
    | .orderId => "order_id"
    | .method  => "method"
    | .settled => "settled"

namespace Payments
  def id      : PaymentCol := .id
  def orderId : PaymentCol := .orderId
  def method  : PaymentCol := .method
  def settled : PaymentCol := .settled
end Payments

def Table.leftJoin (l r : Table) : Table where
  name   := s!"{l.name} LEFT JOIN {r.name}"
  Col    := Sum l.Col r.Col
  decEq  := inferInstance
  colTy  := fun
    | .inl c => l.colTy c
    | .inr c => (r.colTy c).makeNullable
  colSql := fun
    | .inl c => s!"{l.name}.{l.colSql c}"
    | .inr c => s!"{r.name}.{r.colSql c}"

def Table.left (_l : Table) {r : Table} (c : _l.Col) : Sum _l.Col r.Col := .inl c
def Table.right {l : Table} (_r : Table) (c : _r.Col) : Sum l.Col _r.Col := .inr c

/-! ## 2. Proof-Checked Core AST -/

inductive Expr (t : Table) : ColTy → Type where
  | col       : (c : t.Col) → Expr t (t.colTy c)
  | lit       : (ct : ColTy) → ct.toType → Expr t ct
  | eq        : Expr t ⟨b, n1⟩ → Expr t ⟨b, n2⟩ → Expr t ⟨.bool, n1 || n2⟩
  | gt        : Expr t ⟨.int, n1⟩ → Expr t ⟨.int, n2⟩ → Expr t ⟨.bool, n1 || n2⟩
  | and       : Expr t ⟨.bool, false⟩ → Expr t ⟨.bool, false⟩ → Expr t ⟨.bool, false⟩
  | isNotNull : Expr t ⟨b, true⟩ → Expr t ⟨.bool, false⟩
  | coalesce  : Expr t ⟨b, true⟩ → Expr t ⟨b, false⟩ → Expr t ⟨b, false⟩

def Row (t : Table) : List t.Col → Type
  | []      => PUnit
  | c :: cs => (t.colTy c).toType × Row t cs

structure Query (t : Table) (cols : List t.Col) where
  nonEmpty    : cols ≠ [] := by decide
  distinct    : cols.Nodup := by decide
  whereClause : Expr t ⟨.bool, false⟩ := .lit ⟨.bool, false⟩ true

inductive AggExpr (t : Table) (keys : List t.Col) : ColTy → Type where
  | key      : (c : t.Col) → (inKeys : c ∈ keys := by decide) → AggExpr t keys (t.colTy c)
  | countAll : AggExpr t keys ⟨.int, false⟩
  | sum      : (c : t.Col) → (isInt : (t.colTy c).base = .int := by decide)
             → AggExpr t keys ⟨.int, true⟩
  | litInt   : Int → AggExpr t keys ⟨.int, false⟩
  | gt       : AggExpr t keys ⟨.int, n1⟩ → AggExpr t keys ⟨.int, n2⟩
             → AggExpr t keys ⟨.bool, n1 || n2⟩
  | coalesce : AggExpr t keys ⟨b, true⟩ → AggExpr t keys ⟨b, false⟩
             → AggExpr t keys ⟨b, false⟩

abbrev AggItem (t : Table) (keys : List t.Col) :=
  Sigma fun ct => AggExpr t keys ct

def AggRow (t : Table) (keys : List t.Col) : List (AggItem t keys) → Type
  | []           => PUnit
  | ⟨ct, _⟩ :: r => ct.toType × AggRow t keys r

structure GroupedQuery (t : Table) (keys : List t.Col) (items : List (AggItem t keys)) where
  nonEmptyKeys  : keys ≠ [] := by decide
  nonEmptyItems : items.length > 0 := by decide
  having        : Option (AggExpr t keys ⟨.bool, false⟩) := none

/-! ## 3. Parameterized SQL Compiler & Row Decoder -/

inductive SqlParam where
  | int  : Int → SqlParam
  | text : String → SqlParam
  | bool : Bool → SqlParam
  | null : SqlParam
  deriving Repr

def SqlParam.ofValue : (ct : ColTy) → ct.toType → SqlParam
  | ⟨.int,  false⟩, v      => .int v
  | ⟨.int,  true⟩,  some v => .int v
  | ⟨.text, false⟩, v      => .text v
  | ⟨.text, true⟩,  some v => .text v
  | ⟨.bool, false⟩, v      => .bool v
  | ⟨.bool, true⟩,  some v => .bool v
  | ⟨_,     true⟩,  none   => .null

abbrev SqlM := StateM (Array SqlParam)

def bindParam (ct : ColTy) (v : ct.toType) : SqlM String := do
  let ps ← get
  set (ps.push (SqlParam.ofValue ct v))
  pure s!"${ps.size + 1}"

def renderExpr {t : Table} {ct : ColTy} : Expr t ct → SqlM String
  | .col c        => pure (t.colSql c)
  | .lit ct v     => bindParam ct v
  | .eq a b       => return s!"({← renderExpr a} = {← renderExpr b})"
  | .gt a b       => return s!"({← renderExpr a} > {← renderExpr b})"
  | .and a b      => return s!"({← renderExpr a} AND {← renderExpr b})"
  | .isNotNull a  => return s!"({← renderExpr a} IS NOT NULL)"
  | .coalesce a b => return s!"COALESCE({← renderExpr a}, {← renderExpr b})"

def toSql {t : Table} {cols : List t.Col} (q : Query t cols) :
    String × Array SqlParam :=
  let proj := String.intercalate ", " (cols.map t.colSql)
  let (cond, params) := (renderExpr q.whereClause).run #[]
  (s!"SELECT {proj} FROM {t.name} WHERE {cond}", params)

def renderAgg {t : Table} {keys : List t.Col} {ct : ColTy} :
    AggExpr t keys ct → SqlM String
  | .key c _      => pure (t.colSql c)
  | .countAll     => pure "COUNT(*)"
  | .sum c _      => pure s!"SUM({t.colSql c})"
  | .litInt n     => bindParam ⟨.int, false⟩ n
  | .gt a b       => return s!"({← renderAgg a} > {← renderAgg b})"
  | .coalesce a b => return s!"COALESCE({← renderAgg a}, {← renderAgg b})"

def groupedToSql {t : Table} {keys : List t.Col} {items : List (AggItem t keys)}
    (q : GroupedQuery t keys items) : String × Array SqlParam :=
  let (projParts, ps1) :=
    (items.mapM fun ⟨_, e⟩ => renderAgg e).run #[]
  let proj := String.intercalate ", " projParts
  let grp  := String.intercalate ", " (keys.map t.colSql)
  match q.having with
  | none   => (s!"SELECT {proj} FROM {t.name} GROUP BY {grp}", ps1)
  | some h =>
    let (hv, ps2) := (renderAgg h).run ps1
    (s!"SELECT {proj} FROM {t.name} GROUP BY {grp} HAVING {hv}", ps2)

def decodeVal : (ct : ColTy) → SqlParam → Except String ct.toType
  | ⟨.int,  false⟩, .int v  => .ok v
  | ⟨.int,  true⟩,  .int v  => .ok (some v)
  | ⟨.text, false⟩, .text v => .ok v
  | ⟨.text, true⟩,  .text v => .ok (some v)
  | ⟨.bool, false⟩, .bool v => .ok v
  | ⟨.bool, true⟩,  .bool v => .ok (some v)
  | ⟨_,     true⟩,  .null   => .ok none
  | ct,             got     => .error s!"expected {repr ct}, got {repr got}"

def decodeRow (t : Table) : (cols : List t.Col) → List SqlParam → Except String (Row t cols)
  | [],      []      => .ok PUnit.unit
  | c :: cs, v :: vs => return (← decodeVal (t.colTy c) v, ← decodeRow t cs vs)
  | _,       _       => .error "column count mismatch"

/-! ## 4. Fluent API Layer -/

structure FromTable (t : Table) where
  table : Table := t

def from_ (t : Table) : FromTable t := ⟨t⟩

def FromTable.select {t : Table} (_ : FromTable t) (cols : List t.Col)
    (nonEmpty : cols ≠ [] := by decide)
    (distinct : cols.Nodup := by decide) : Query t cols :=
  { nonEmpty, distinct }

def Query.«where» {t : Table} {cols : List t.Col}
    (q : Query t cols) (cond : Expr t ⟨.bool, false⟩) : Query t cols :=
  { q with whereClause := cond }

def Query.andWhere {t : Table} {cols : List t.Col}
    (q : Query t cols) (extra : Expr t ⟨.bool, false⟩) : Query t cols :=
  { q with whereClause := .and q.whereClause extra }

structure GroupedFrom (t : Table) (keys : List t.Col) where
  nonEmptyKeys : keys ≠ [] := by decide

def FromTable.groupBy {t : Table} (_ : FromTable t) (keys : List t.Col)
    (nonEmptyKeys : keys ≠ [] := by decide) : GroupedFrom t keys :=
  { nonEmptyKeys }

def GroupedFrom.select {t : Table} {keys : List t.Col}
    (g : GroupedFrom t keys) (items : List (AggItem t keys))
    (nonEmptyItems : items.length > 0 := by decide) : GroupedQuery t keys items :=
  { nonEmptyKeys := g.nonEmptyKeys, nonEmptyItems }

def GroupedQuery.having {t : Table} {keys : List t.Col} {items : List (AggItem t keys)}
    (q : GroupedQuery t keys items) (cond : AggExpr t keys ⟨.bool, false⟩) :
    GroupedQuery t keys items :=
  { q with having := some cond }

def col {t : Table} (c : t.Col) : Expr t (t.colTy c) := .col c
def litInt {t : Table} (n : Int) : Expr t ⟨.int, false⟩ := .lit ⟨.int, false⟩ n
def litText {t : Table} (s : String) : Expr t ⟨.text, false⟩ := .lit ⟨.text, false⟩ s
def litBool {t : Table} (b : Bool) : Expr t ⟨.bool, false⟩ := .lit ⟨.bool, false⟩ b

def key {t : Table} {keys : List t.Col} (c : t.Col)
    (inKeys : c ∈ keys := by decide) : AggItem t keys :=
  ⟨_, .key c inKeys⟩

def countAll {t : Table} {keys : List t.Col} : AggItem t keys :=
  ⟨_, .countAll⟩

def sum {t : Table} {keys : List t.Col} (c : t.Col)
    (isInt : (t.colTy c).base = .int := by decide) : AggItem t keys :=
  ⟨_, .sum c isInt⟩

/-! ## 5. SQL Macro Layer With Bidirectional `$(...)` Splicing -/

open Lean in
private def mkDotCol (c : Ident) : MacroM (TSyntax `term) :=
  let dotId := mkIdentFrom c (`_root_ ++ c.getId)
  `(.$dotId)

declare_syntax_cat sqlExpr

syntax ident                                : sqlExpr
syntax "$(" term ")"                        : sqlExpr
syntax sqlExpr " = " sqlExpr                : sqlExpr
syntax sqlExpr " > " sqlExpr                : sqlExpr
syntax sqlExpr " AND " sqlExpr              : sqlExpr
syntax sqlExpr " IS NOT NULL"               : sqlExpr
syntax "COALESCE(" sqlExpr ", " sqlExpr ")" : sqlExpr
syntax "int(" term ")"                      : sqlExpr
syntax "text(" term ")"                     : sqlExpr
syntax "bool(" term ")"                     : sqlExpr
syntax "(" sqlExpr ")"                      : sqlExpr

syntax "SQL_EXPR(" sqlExpr ")"                          : term
syntax "SELECT " ident,+ " FROM " term " WHERE " sqlExpr : term

macro_rules
  | `(sqlExpr| $c:ident)               => do pure `(Expr.col $(← mkDotCol c))
  | `(sqlExpr| $($e:term))             => pure e
  | `(sqlExpr| $a = $b)                => `(Expr.eq (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(sqlExpr| $a > $b)                => `(Expr.gt (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(sqlExpr| $a AND $b)              => `(Expr.and (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(sqlExpr| $a IS NOT NULL)         => `(Expr.isNotNull (SQL_EXPR($a)))
  | `(sqlExpr| COALESCE($a, $b))       => `(Expr.coalesce (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(sqlExpr| int($v))                => `(litInt $v)
  | `(sqlExpr| text($v))               => `(litText $v)
  | `(sqlExpr| bool($v))               => `(litBool $v)
  | `(sqlExpr| ($e))                   => `(SQL_EXPR($e))
  | `(SQL_EXPR($e))                    => `(sqlExpr| $e)
  | `(SELECT $cs,* FROM $tbl WHERE $w) => do
      let dots ← cs.getElems.mapM mkDotCol
      `((from_ $tbl) |>.select [ $dots,* ] |>.«where» (SQL_EXPR($w)))

/-! ## 6. Example Usage Across `Users`, `Orders`, and `Payments` -/

-- Macro-built predicate reused inside a fluent query on Payments
def settledCard : Expr Payments ⟨.bool, false⟩ :=
  SQL_EXPR(settled = bool(true) AND method = text("card"))

def cardPayments :=
  (from_ Payments)
    |>.select [Payments.id, Payments.orderId, Payments.method]
    |>.«where» settledCard

-- Fluent expression spliced into a static SQL macro on Users, then refined
def minUserId (n : Int) : Expr Users ⟨.int, false⟩ :=
  litInt n

def searchUsers (onlyActive : Bool) (minId : Int) :
    Query Users [Users.id, Users.name] :=
  let base :=
    SELECT id, name FROM Users
    WHERE id > $(minUserId minId)
  if onlyActive then
    base |>.andWhere (.eq (col Users.active) (litBool true))
  else
    base

-- Three-table chain: Users LEFT JOIN Orders LEFT JOIN Payments
def UsersOrders : Table := Users.leftJoin Orders
def FullLedger  : Table := UsersOrders.leftJoin Payments

def ledgerQuery :=
  (from_ FullLedger)
    |>.select [
      Sum.inl (Sum.inl Users.name),
      Sum.inl (Sum.inr Orders.total),
      Sum.inr Payments.method
    ]
    |>.«where» (
      .coalesce
        (.gt (col (Sum.inl (Sum.inr Orders.total))) (litInt 100))
        (litBool false)
    )

-- Grouped query on Orders with compile-time key membership and HAVING
def highVolumeUsers :=
  (from_ Orders)
    |>.groupBy [Orders.userId]
    |>.select [key Orders.userId, countAll, sum Orders.total]
    |>.having (.gt .countAll (.litInt 2))
```

---

## 5. Application Layer (`Codd.Codec` & `Codd.Repo`)

Application developers interact with plain Lean structures and refined types instead of `PUnit`-terminated product tuples:

```lean
structure PositiveCents where
  val : Int
  pos : val > 0
  deriving DecidableEq, Repr

structure Email where
  raw   : String
  valid : raw.contains '@' = true
  deriving DecidableEq, Repr

structure OrderRecord where
  id     : Int
  userId : Int
  total  : PositiveCents
  deriving Repr
```

Target surface for `def_table` and service-layer repositories:

```lean
def_table Orders (dialect := Postgres) where
  id     : Int           @sql("id")      @pk @generated
  userId : Int           @sql("user_id") @fk(Users.id)
  total  : PositiveCents @sql("total")   @check(total > 0)

def checkoutSummary (userId : Int) : AppM CheckoutView :=
  Repo.withTransaction do
    let user ← Repo.findById Users userId
      |>.getOrThrow (.notFound "user")

    let unpaid :=
      (from_ Orders)
        |>.select [Orders.id, Orders.total]
        |>.«where» (SQL_EXPR(userId = $(litInt userId) AND total > int(0)))
        |> Repo.fetchAs (fun (id, total, _) => (id, total))

    pure { userName := user.name, openOrders := ← unpaid }
```

---

## 6. Production Roadmap

1. **Parameterize `Codd.Core` by `Dialect`:** Thread `d : Dialect` through `ColTy`, `Table`, `Expr`, and `AggExpr`, and emit a driver-neutral `:pN` parameter IR rewritten to `$N` (+ type OIDs) for PostgreSQL and occurrence-ordered `?` for SQLite.
2. **Replace `Sum` chains with aliased `From` trees:** Model multi-table joins and self-joins (`Users AS manager`, `Users AS report`) with explicit `ON` predicates (`Expr d scope ⟨.bool, false⟩`) and alias resolution so deep `Sum.inl (Sum.inr ...)` nesting disappears.
3. **Complete relational algebra & DML:** Add `DISTINCT`, `ORDER BY` (`ASC`/`DESC`, `NULLS FIRST`/`LAST`), `LIMIT`/`OFFSET`, `RIGHT`/`FULL` joins, set operations (`UNION`, `INTERSECT`, `EXCEPT`), CTEs (`WITH` / `WITH RECURSIVE`), window functions, `INSERT` (enforcing required vs. defaulted/generated columns), `UPDATE` with `PatchField` (`keep | set | clear` only when nullable), and `DELETE`.
4. **Custom elaborator diagnostics & fast proofs:** Replace raw `by decide` failures on wide tables (40–100+ columns) with reflection lemmas and custom `throwError` messages (e.g., naming the exact duplicate column or ungrouped column).
5. **Schema drift verification & streaming drivers:** Export canonical JSON snapshots from `def_table` to diff against `information_schema` / `PRAGMA table_info` in CI, and wire prepared-statement caching, cursor streaming, savepoints, and structured constraint error codes in `Codd.Driver.*`.
