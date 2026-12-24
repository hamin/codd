# Codd — Module-by-Module Usage Guide

This guide walks through every Lake library in Codd, from the pure relational core up to live database drivers.

---

## 1. `Codd.Core` — Standards, Dialect, Tables, Scopes & AST

**Import:** `import Codd.Core` (zero `IO`, zero C dependencies)

### SQL Standards & Feature Gating (`Codd.Core.Standard`)
Codd models ISO/IEC 9075 editions starting at **SQL:1999** (`sql99`, `sql2003`, `sql2008`, `sql2011`, `sql2016`, `sql2023`) and concrete `SqlFeature` capabilities (e.g., `.windowFunctions`, `.jsonValue`, `.anyValueAgg`, `.returning`).

Beyond-baseline AST nodes carry an erased proof obligation discharged by `by codd_feature`:
```lean
-- Fails at compile time on Ansi99; succeeds on Ansi2016, Postgres, and Sqlite
Expr.jsonValue (ok := by codd_feature) (Events.col .payload) "$.kind"
```

### Core Invariants & Custom Diagnostics (`Codd.Core.Tactics`)
Illegal SQL is rejected at compile time with targeted diagnostics:
- `codd_nonempty` — rejects empty `SELECT` / `GROUP BY` / `INSERT` lists.
- `codd_nodup` — rejects duplicate columns in `SELECT` or `INSERT`/`UPDATE`.
- `codd_in_keys` — rejects bare columns in grouped `SELECT` / `HAVING` not in `GROUP BY`.
- `codd_disjoint_aliases` — rejects duplicate table aliases in `JOIN`s.
- `codd_feature` — rejects features unsupported by the chosen `Dialect`.
- `codd_insert_required` — rejects `INSERT` missing non-nullable columns without `@generated` or `@default`.

### Aliased `Scope` & `ColRef` (`Codd.Core.Scope`)
Instead of nested `Sum.inl (Sum.inr ...)` chains, `From d scope` tracks an ordered list of `ScopeEntry d` (`alias`, `table`, `nullable`):
- `Scope.single Users "u"` — single-table non-nullable scope.
- `Scope.merge .left s1 s2` — automatically marks `s2` nullable.
- `colRef "o" Orders.total` — resolves `"o"` via `HasAlias` to a typed `ColRef` with O(1) `DecidableEq`.

---

## 2. `Codd.Dialect` — Pure-Lean Dialects

**Import:** `import Codd.Dialect` (zero `IO`, zero C dependencies)

Ships three built-in pure-Lean dialects:

| Dialect | Types | Placeholders | Wire Type |
| --- | --- | --- | --- |
| `AnsiSql std` (`Ansi99`..`Ansi2023`) | `AnsiTy` (`int`, `bigint`, `numeric`, `text`, `bool`, `timestamp`, `json`) | `?` | `AnsiWire` |
| `Postgres` | `PgTy` (`int4`, `int8`, `numeric`, `text`, `bool`, `timestamptz`, `uuid`, `bytea`, `json`, `jsonb`) | `$1, $2, ...` | `PgWire` (with PostgreSQL OIDs) |
| `Sqlite` | `SqliteTy` (`integer`, `real`, `text`, `bool`, `blob`, `json`) | `?` | `SqliteWire` |

### Writing Portable ANSI SQL
Parameterize tables by `Ansi99` (or `Ansi2016`) to statically guarantee no vendor extensions or newer-standard features leak into your query:
```lean
def_table Items (dialect := Ansi99) (sql := "items") where
  id     : .int  @sql("id")     @pk @generated
  name   : .text @sql("name")
  amount : .int  @sql("amount")
```

### Extending with Custom Types or New Dialects (e.g., MySQL)
Because `Dialect` is a plain Lean `structure`:
1. Extend an existing dialect's `Ty` via `Sum PgTy MyEnumTy` and provide `toLean`, `typeSql`, `encode`, `decode`, and operator instances (`SqlEq`, `SqlOrd`, `SqlNumeric`, `SqlText`, `SqlJson`, `SqlCast`).
2. Or define a brand-new `Dialect` (e.g., `MySql` with backtick `quoteIdent`, `?` placeholders, and `MySqlWire`) without modifying `Codd.Core` or `Codd.Sql`.

---

## 3. `Codd.Sql` — IR, Renderer, Fluent API & SQL Macros

**Import:** `import Codd.Sql`

### Driver-Neutral IR (`Codd.Sql.IR` & `Codd.Sql.Render`)
Every renderer (`toSql`, `exprQueryToSql`, `groupedToSql`, `setOpToSql`, `withToSql`, `insertToSql`, `updateToSql`, `deleteToSql`) builds a structured `SqlFragment d` (literal text chunks + typed `d.Wire` params) and renders to `RenderedSql d`:
- `SqlFragment.render` — uses the dialect's placeholders (`$1, $2` for Postgres, `?` for SQLite/ANSI).
- `SqlFragment.renderNeutral` — emits driver-neutral `:p1, :p2, ...` IR.
- Pagination adapts to dialect capabilities: `LIMIT n OFFSET m` on Postgres/SQLite, and ISO SQL:2008 `OFFSET m ROWS FETCH FIRST n ROWS ONLY` on ANSI dialects.
- SQL:2016 JSON (`JSON_VALUE`, `JSON_QUERY`, `JSON_EXISTS`) renders natively on ANSI/Postgres and maps to SQLite JSON1 (`json_extract`, `json_type(...) IS NOT NULL`) on `Sqlite`.

### Unified Drizzle-Style Fluent API (`Codd.Sql.Fluent`)
Uses 100% SQL vocabulary (`.distinct`, `.where_`, `.andWhere`, `.orWhere`, `.groupBy`, `.having`, `.orderBy`, `.limit`, `.offset`) with typed `ScopeRef` closures, direct Lean literals (`10`, `true`, `"A%"`) via `AsExpr`, Drizzle-style prefix combinators (`eq`, `gt`, `and_`, `or_`, `not_`), and opt-in scoped infix operators (`open scoped Codd.Sql`):

```lean
open scoped Codd.Sql

-- Single-table SELECT + WHERE + ORDER BY + LIMIT
let q :=
  Users.query
    |>.selectCols [.id, .name]
    |>.where_ (fun u => (u .id .> 10) .&& (u .active .== true))
    |>.orderBy (fun u => [(u .id).descNullsLast])
    |>.limit 20

-- Or with Drizzle-style prefix combinators (no infix operators needed)
let qPrefix :=
  Users.query
    |>.selectCols [.id, .name]
    |>.where_ (fun u => and_ (gt (u .id) 10) (eq (u .active) true))
    |>.orderBy (fun u => [desc (u .id) .nullsLast])
    |>.limit 20

-- Self-join (Users AS emp LEFT JOIN Users AS mgr) — zero manual scope boilerplate!
let orgQ :=
  fromAs Users "emp"
    |>.leftJoin Users "mgr" (fun s => (s.col "emp" Users .managerId .== s.col "mgr" Users .id).orFalse)
    |>.select [colRef "emp" Users.name, colRef "mgr" Users.name]

-- SQL:2003 Window function
let winQ :=
  Orders.query
    |>.selectExprs [
      selectExpr (Orders.col .total),
      selectWin
        (.rowNumber (ok := by codd_feature)
          { partitionBy := [ColRef.ofSingle Orders.userId]
            orderBy := [(Orders.col .total).desc] })
        (alias := some "rn")
    ]
    |>.orderBy (fun o => [(o .total).desc])

-- Set operations (type-checked matching projections)
let combined := q1.union q2

-- DML
let ins := insertInto Users [assign Users.name "Alice"] (returningCols := [Users.id])
let upd := updateTable Users [assign Users.name "Alicia"]
             (whereClause := some (.eq (Users.col .id) 1))
let del := deleteFrom Users (whereClause := some (.eq (Users.col .id) 1))
```

### SQL Macros (`Codd.Sql.Macro`)
```lean
open Codd.Sql.Macro

let minId : Expr Postgres (Scope.single Users) ⟨.int8, false⟩ := litInt 10

-- SELECT with WHERE, LIMIT, and $(...) splicing
let q := SELECT id, name FROM Users WHERE id > $(minId) AND active = bool(true) LIMIT 5

-- SELECT DISTINCT
let qDistinct := SELECT DISTINCT name FROM Users

-- Standalone SQL_EXPR
let pred : Expr Postgres (Scope.single Users) ⟨.bool, false⟩ :=
  SQL_EXPR(active = bool(true) AND (id > int(0) OR name LIKE text("A%")))

-- DELETE macro
let del := DELETE FROM Users WHERE id = int(42)
```

---

## 4. `Codd.Codec` — Domain Codecs, Refined Types & `PatchField`

**Import:** `import Codd.Codec`

### Refined Domain Types (`Codd.Codec.Refined`)
Built-in refined types with smart constructors and `Codec` instances for `Postgres`, `Sqlite`, and `AnsiSql`:
- `PositiveCents` (`val > 0`, `PositiveCents.mk?`)
- `Email` (`raw.contains '@' = true`, `Email.mk?`)
- `NonEmptyText` (`raw.isEmpty = false`, `NonEmptyText.mk?`)

### Type-Safe Partial Updates (`Codd.Codec.Patch`)
`PatchField α nullable` has three constructors:
- `.keep` — omit column from `UPDATE ... SET`
- `.set v` — set column to `v`
- `.clear` — set column to `NULL` (**only compiles when `nullable = true`**)

```lean
let okPatch : UsersPatch := { name := .set "Alice", email := .clear } -- compiles (`email` is @nullable)
-- let badPatch : UsersPatch := { name := .clear }                    -- compile error! (`name` is non-null)
```

---

## 5. `Codd.Repo` — `def_table`, Repositories, Mock Driver & Schema Drift

**Import:** `import Codd.Repo`

### `def_table` Macro (`Codd.Repo.DefTable`)
Supported column attributes: `@sql("col_name")`, `@nullable`, `@pk`, `@generated`, `@default`, `@unique`, `@fk("target")`, `@check("expr")`.

Generates:
1. `inductive <Name>Col` (`DecidableEq`, `Repr`, `BEq`)
2. `@[reducible] def <Name> : Table <Dialect>`
3. Column aliases (`<Name>.<col>`)
4. `structure <Name>Record`
5. `structure <Name>Patch`

### Transport-Agnostic Driver Interface (`Codd.Repo.Driver`)
```lean
class SqlConnection (d : outParam Dialect) (Conn : Type) where
  queryRaw : Conn → RenderedSql d → IO (Except DbError (Array (List d.Wire)))
  execRaw  : Conn → RenderedSql d → IO (Except DbError Nat)
  close    : Conn → IO Unit

class SqlTransactional (d : outParam Dialect) (Conn : Type) extends SqlConnection d Conn where
  beginTx / commit / rollback / savepoint / releaseSavepoint / rollbackToSavepoint
```
Because `d` is an `outParam` and `Dialect` is pure Lean, any backend—C FFI (`libsqlite3`, `libpq`), `MockConn`, or a future pure-Lean TCP wire driver—plugs straight into `RepoM` with zero changes to queries or business logic.

### Repository Operations (`Codd.Repo.Monad`)
- `Repo.run conn action`
- `Repo.fetchRows`, `Repo.fetchAs`, `Repo.fetchOne?`, `Repo.fetchExprRows`, `Repo.fetchGroupedRows`
- `Repo.insertOne`, `Repo.insertReturning`, `Repo.updateWhere`, `Repo.deleteWhere`
- `Repo.withTransaction`, `Repo.withSavepoint`, `Repo.getOrThrow`

### Unit Testing with `MockConn` (`Codd.Repo.MockDriver`)
```lean
let mock ← MockConn.create Postgres
let res ← Repo.run mock do
  Repo.withTransaction do
    let _ ← Repo.insertOne (insertInto Users [assign Users.name "Bob"])
let events ← mock.getEvents -- #[.beginTx, .exec ..., .commit]
```

### Schema Snapshots & Drift Verification (`Codd.Repo.Schema`)
```lean
let json := Schema.toJson Users              -- Canonical JSON snapshot for CI
let drifts := Schema.diffColumns Users live  -- Detects missing/extra cols, type & nullability drift
```

---

## 6. `Codd.Driver.Sqlite` & `Codd.Driver.Postgres`

### SQLite (`import Codd.Driver.Sqlite`)
Backed by `libsqlite3` FFI with prepared statements, `:memory:` support, foreign keys enabled by default, structured constraint mapping (`DbError.uniqueViolation`, `.foreignKeyViolation`, `.checkViolation`, `.notNullViolation`), and `PRAGMA table_info` schema introspection:

```lean
let .ok conn ← Codd.Driver.Sqlite.openDb ":memory:" | throw ...
let _ ← Codd.Driver.Sqlite.execSql conn "CREATE TABLE users (...);"
let .ok liveCols ← Codd.Driver.Sqlite.tableInfo conn "users" | throw ...
let drifts := Schema.diffColumns SqUsers liveCols
```

### PostgreSQL (`import Codd.Driver.Postgres`)
Backed by `libpq` FFI (`PQexecParams` with PostgreSQL type OIDs from `PgWire`), scoped `PgPool`, transactions/savepoints, and SQLSTATE → `DbError` mapping (`23505` unique, `23503` FK, `23514` check, `23502` not-null):

```lean
let .ok conn ← Codd.Driver.Postgres.connect "postgres://localhost/mydb" | throw ...
let res ← Repo.run conn do
  Repo.fetchRows (SELECT id, name FROM PgUsers WHERE active = bool(true))
```

---

## 7. `Codd.Compliance` — ISO SQL Tracking

Run `lake exe codd_compliance` to regenerate [COMPLIANCE.md](../COMPLIANCE.md) directly from `Codd.Compliance.registry` and the live dialect capability definitions (`Ansi99`, `Ansi2016`, `Postgres`, `Sqlite`).
