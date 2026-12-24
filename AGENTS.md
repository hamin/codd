# AGENTS.md — Codd (Lean 4)

Guidance for AI coding agents and contributors working in this repository.

## Project Overview

**Codd** is a modular, dependently typed SQL query builder, ISO/IEC 9075 standards kit (**SQL:1999** baseline through **SQL:2023**; SQL:1992 intentionally omitted), and application data layer for Lean 4 (`lean-toolchain`: `leanprover/lean4:v4.35.0-rc3`).

### Module Dependency Hierarchy (Strictly Downward, Zero Cycles)

| Library | Depends On | Notes |
| --- | --- | --- |
| `Codd.Core` | *(none)* | Pure Lean. `SqlStandard`, `SqlFeature`, `Dialect`, `Table`, `Scope`, `Expr`, `Query`, `Row`, `codd_*` tactics. |
| `Codd.Dialect` | `Codd.Core` | Pure Lean. `AnsiSql` (`Ansi99`..`Ansi2023`), `Postgres` (`PgTy`, `PgWire` + OIDs), `Sqlite` (`SqliteTy`, `SqliteWire`). Zero C deps. |
| `Codd.Sql` | `Codd.Core` | Pure Lean. Driver-neutral `SqlFragment` IR, SQL renderer, unified Drizzle-style fluent API, SQL macros (`SELECT`, `DELETE`, `SQL_EXPR`). |
| `Codd.Codec` | `Codd.Core`, `Codd.Dialect` | Pure Lean. `Codec`, `RowCodec`, `DecodeError`, refined types (`PositiveCents`, `Email`, `NonEmptyText`), `PatchField`. |
| `Codd.Repo` | `Codd.Sql`, `Codd.Codec` | `def_table` macro, transport-agnostic `SqlConnection`/`SqlTransactional`/`SqlPool`, `RepoM`, `DbError`, `MockConn`, `Schema` drift checks. |
| `Codd.Compliance` | `Codd.Core`, `Codd.Dialect` | ISO feature registry and `COMPLIANCE.md` Markdown generator. |
| `Codd.Driver.Sqlite` | `Codd.Dialect`, `Codd.Repo` | `libsqlite3` C FFI (`Codd/Driver/Sqlite/ffi.c`) + `PRAGMA table_info` drift helper. |
| `Codd.Driver.Postgres` | `Codd.Dialect`, `Codd.Repo` | `libpq` C FFI (`Codd/Driver/Postgres/ffi.c`) + SQLSTATE → `DbError` mapping. |
| `Codd` | pure libs above | Umbrella re-export. Never imports C FFI drivers. |

**Hard boundary:** Pure libraries (`Codd.Core`, `Codd.Dialect`, `Codd.Sql`, `Codd.Codec`, `Codd.Repo`, `Codd.Compliance`, `Codd`) must **never** depend on C FFI or `Codd.Driver.*`. Keep `Codd.Dialect.*` 100% pure Lean so future pure-Lean wire drivers (e.g., Postgres v3 TCP, MySQL) can implement `SqlConnection`/`SqlTransactional`/`SqlPool` without touching queries, codecs, or repositories.

---

## Essential Commands

```bash
# Build pure umbrella library (no C dependencies)
lake build Codd

# Build native C FFI drivers
lake build Codd.Driver.Sqlite Codd.Driver.Postgres

# Run full test suite (render, ISO compliance, compile-time negative tests, live SQLite :memory:)
lake test

# Regenerate COMPLIANCE.md from Codd.Compliance.registry
lake exe codd_compliance
```

---

## Core Architectural Invariants

1. **Zero stringly-typed column references in user code:** Every table uses a closed `inductive` column type with `DecidableEq`. Wire SQL names exist only in `Table.colSql`.
2. **Compile-time legality in erased `Prop`:** Enforce non-empty/duplicate-free `SELECT` projections, 3-valued `NULL` propagation (`COALESCE`/`IS NOT NULL` required before `WHERE`/`HAVING`/`ON`), `GROUP BY` key membership, disjoint `JOIN` aliases, dialect capability gates (`d.supports f = true`), required `INSERT` columns, and nullable-only `PatchField.clear`.
3. **One unified fluent API (`Codd.Sql.Fluent`):** Prefer SQL vocabulary (`.distinct`, `.where_`, `.andWhere`, `.orWhere`, `.groupBy`, `.having`, `.orderBy`, `.limit`, `.offset`) with `ScopeRef` closures so users never declare manual scope `abbrev`s. Keep infix operators (`scoped infix`) opt-in via `open scoped Codd.Sql`.
4. **No `sorry` in library code.**

---

## Lean 4 Engineering Conventions & Gotchas

Follow these rules to avoid elaboration regressions and ABI bugs:

- **Reducibility for typeclass & dot-notation ergonomics:**
  - Keep `AnsiSql`, `Postgres`, `Sqlite`, `def_table` table defs, `ColTy.toType`, `Scope.single`, `Scope.merge`, `Scope.markNullable`, `ColRef.ty`, `ColRef.ofSingle`, `Row`/`ExprRow`/`AggRow`/`TableRow`, and `selectExpr`/`aggKey`/`aggSum` marked `@[reducible]` (or `abbrev`).
  - Pattern-match on `Bool` instead of using `if ... then ... else ...` inside type-level functions (`ColTy.toType`, `ColRef.ty`, `applyNull`) so types reduce at reducible transparency.
  - Destructure structs in `Scope.markNullable` (`| ⟨a, t, _⟩ :: es => ⟨a, t, true⟩ :: ...`) rather than `{ e with nullable := true }` so `.table` projections don't block `HasAlias`.
  - Do **not** mark proof-carrying wrappers like `colOf` `@[reducible]` (keep their *return type* reducible, not their proof term body) to avoid `isDefEq` heartbeat spikes.
- **Typeclass parameter ordering:** Place operator typeclasses (`[SqlEq d b]`, `[SqlOrd d b]`, `[SqlNumeric d b]`, `[SqlText d b]`, `[SqlJson d j]`, `[AsExpr ...]`) **after** explicit `Expr` arguments so Lean elaborates operands first. Keep `d : outParam Dialect` on `SqlConnection` and `SqlTransactional`.
- **Dot-notation namespaces & field names:** Define fluent methods on `From`, `Query`, `ExprQuery`, `GroupedQuery`, `Table`, and `Expr` in `namespace Codd.Core` (or `_root_.Codd.Core.*`). Name internal AST fields `isDistinct`, `whereClause`, `havingClause`, `orderByClause`, `limitClause`, `offsetClause` so they never collide with public fluent methods.
- **Macro hygiene:** Use non-reserved tokens (`&"dialect"`, `&"sql"`) for lowercase keywords in `syntax` rules so they never shadow normal Lean identifiers. Split multi-word SQL keywords into separate string tokens (`" IS " "NOT " "NULL"`).
- **C FFI ABI (`Codd/Driver/*/ffi.c`):**
  - Lean 4 passes **boxed (`@&`) arguments before unboxed scalar arguments** (`UInt32`, `Int64`, `Float`). Always declare Lean `@[extern]` parameters in `(boxed..., scalar...)` order to match C signatures exactly.
  - Pass only primitive/external types across FFI; never depend on Lean's internal constructor tag/scalar layout for ADTs like `SqliteWire` or `PgWire`.
  - On macOS, do **not** add `-L/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/lib` to `moreLinkArgs` (it shadows Lean's bundled `libc++.a`); link Homebrew `sqlite`/`libpq` dirs directly.

---

## Adding New SQL Features Checklist

When implementing a new ISO SQL feature or vendor extension:
1. Add/verify the `SqlFeature` entry in `Codd/Core/Standard.lean` and dialect support flags in `Codd/Dialect/*.lean`.
2. Add the typed AST node in `Codd/Core/Expr.lean` or `Query.lean`, renderer in `Codd/Sql/Render.lean`, and fluent/macro surface in `Codd/Sql/Fluent.lean` / `Macro.lean`.
3. Add positive tests in `Tests/Compliance/Standards.lean` (and live SQLite execution in `Tests/SqliteIntegrationTests.lean` when supported by SQLite) plus negative compile-time rejection tests in `Tests/Negative/IllegalQueries.lean`.
4. Update `Codd.Compliance.registry` in `Codd/Compliance.lean`, run `lake exe codd_compliance` to refresh `COMPLIANCE.md`, and verify `lake test` passes.
