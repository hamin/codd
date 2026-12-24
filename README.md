# Codd

**Codd** is a modular, dependently typed SQL query builder, ISO SQL standards kit, and application data layer for Lean 4.

- **Zero stringly-typed columns:** Closed per-table column sum types (`UsersCol`, `OrdersCol`) with compile-time checking.
- **Compile-time SQL invariants in erased `Prop`:** Non-empty & duplicate-free `SELECT` projections, 3-valued SQL `NULL` propagation (`COALESCE` / `IS NOT NULL` required before `WHERE`/`HAVING`/`ON`), `GROUP BY` key membership proofs, disjoint `JOIN` aliases, required `INSERT` columns, and nullable-only `PatchField.clear`.
- **Dual composable surfaces over one AST:** PyDep-style fluent combinators and SQL macros (`SELECT ... FROM ... WHERE ...`, `SQL_EXPR(...)`) with bidirectional `$(...)` splicing.
- **ISO SQL standards & capability gating:** Baseline **SQL:1999** through **SQL:2023** (including SQL:2003 window functions and SQL:2016 SQL/JSON), tracked in [COMPLIANCE.md](COMPLIANCE.md).
- **Transport-agnostic drivers:** Pure-Lean dialects (`Ansi99`–`Ansi2023`, `Postgres`, `Sqlite`) decoupled from execution drivers (`libsqlite3`, `libpq`, `MockConn`, or future pure-Lean wire drivers).

---

## Quick Taste of the DSL

### 1. Declare Tables with `def_table`

```lean
import Codd

open Codd.Core Codd.Dialect Codd.Sql Codd.Sql.Macro Codd.Codec Codd.Repo
open scoped Codd.Sql -- opt-in infix operators (.==, .>, .&&, .||, .+, ...)

def_table Users (dialect := Postgres) (sql := "users") where
  id        : .int8 @sql("id")         @pk @generated
  name      : .text @sql("name")
  email     : .text @sql("email")      @nullable @unique
  managerId : .int8 @sql("manager_id") @nullable @fk("users.id")
  active    : .bool @sql("active")     @default

def_table Orders (dialect := Postgres) (sql := "orders") where
  id     : .int8 @sql("id")      @pk @generated
  userId : .int8 @sql("user_id") @fk("users.id")
  total  : .int8 @sql("total")
```

### 2. Drizzle-Style Fluent Queries (Single-Table & Multi-Table `LEFT JOIN`)

```lean
-- Single-table query with direct literals & 100% SQL naming
let activeUsers :=
  Users.query
    |>.selectCols [.id, .name]
    |>.where_ (fun u => (u .id .> 10) .&& (u .active .== true))
    |>.orderBy (fun u => [(u .id).descNullsLast])
    |>.limit 5

-- Multi-table LEFT JOIN with automatic 3-valued NULL propagation (zero scope boilerplate)
let ledgerQ :=
  fromAs Users "u"
    |>.leftJoin Orders   "o" (fun s => (s.col "u" Users  .id .== s.col "o" Orders   .userId).orFalse)
    |>.leftJoin Payments "p" (fun s => (s.col "o" Orders .id .== s.col "p" Payments .orderId).orFalse)
    |>.select [colRef "u" Users.name, colRef "o" Orders.total, colRef "p" Payments.method]
    |>.where_ (fun s => (s.col "o" Orders .total .> 100).orFalse)
    |>.orderBy (fun s => [(s.col "o" Orders .total).descNullsLast])
    |>.limit 10
```

### 3. SQL Macros + Bidirectional `$(...)` Splicing

```lean
let minId : Expr Postgres (Scope.single Users) ⟨.int8, false⟩ := litInt 10

let q :=
  SELECT id, name FROM Users
  WHERE id > $(minId) AND active = bool(true)
  LIMIT 5

let rendered := toSql q
-- rendered.sql    = SELECT "id", "name" FROM "users" WHERE (("id" > $1) AND ("active" = $2)) LIMIT 5
-- rendered.params = #[PgWire.text(20, "10"), PgWire.text(16, "true")]
```

### 4. `GROUP BY` / `HAVING` & `INSERT ... RETURNING`

```lean
-- GROUP BY + HAVING (compile-time key membership check)
let highVolume :=
  Orders.query
    |>.groupByCols [.userId]
    |>.select [
      aggKey (ColRef.ofSingle Orders.userId),
      aggCountAll (alias := some "order_count"),
      aggSum (Orders.col .total) (alias := some "total_spend")
    ]
    |>.having (.gt .countAll 2)

-- INSERT ... RETURNING (gated on `d.supports .returning = true`)
let ins := insertInto Users [assign Users.name "Alice"] (returningCols := [Users.id])
```

### 5. Execute in `RepoM` with Transactions & Savepoints

```lean
import Codd.Driver.Sqlite

def checkout (conn : SqliteConn) : IO (Except DbError Unit) :=
  Repo.run conn do
    Repo.withTransaction do
      let _ ← Repo.insertOne (insertInto SqUsers [assign SqUsers.name "Alice", assign SqUsers.email "alice@example.com"])
      Repo.withSavepoint "optional_step" do
        let _ ← Repo.fetchRows (SELECT id, name FROM SqUsers)
        pure ()
```

---

## Consumption Profiles

| Profile | Lake Libraries | C Dependencies |
| --- | --- | --- |
| **Pure SQL builder** | `Codd.Core`, `Codd.Dialect`, `Codd.Sql` | None |
| **SQL + domain codecs** | + `Codd.Codec` | None |
| **App layer + mock/custom driver** | + `Codd.Repo` | None |
| **SQLite live driver** | + `Codd.Driver.Sqlite` | `libsqlite3` |
| **PostgreSQL live driver** | + `Codd.Driver.Postgres` | `libpq` |
| **Full umbrella** | `Codd` (+ chosen driver) | Only the driver you import |

---

## Building, Testing & Compliance

```bash
# Build pure libraries
lake build Codd

# Build native drivers
lake build Codd.Driver.Sqlite Codd.Driver.Postgres

# Run full test suite (render, ISO compliance, negative compile-time tests, live SQLite :memory:)
lake test

# Regenerate COMPLIANCE.md from the Lean registry
lake exe codd_compliance
```

---

## Documentation

- **[Module-by-Module Usage Guide](docs/modules.md)** — Detailed examples for `Codd.Core`, `Codd.Dialect`, `Codd.Sql`, `Codd.Codec`, `Codd.Repo`, `Codd.Driver.Sqlite`, `Codd.Driver.Postgres`, and `Codd.Compliance`.
- **[SQL Standards Compliance Matrix](COMPLIANCE.md)** — Auto-generated coverage across SQL:1999, SQL:2003, SQL:2008/2011, SQL:2016 JSON, SQL:2023, and vendor extensions.
- **[Original Design Document](codd-design.md)** — Background and core invariants.
