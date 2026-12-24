import Codd.Sql
import Codd.Codec
import Codd.Repo.Driver

namespace Codd.Repo

open Codd.Core Codd.Sql Codd.Codec

/-- Application repository monad carrying a database connection and structured `DbError`. -/
abbrev RepoM (Conn : Type) := ReaderT Conn (ExceptT DbError IO)

namespace Repo

def run {Conn : Type} (conn : Conn) (m : RepoM Conn α) : IO (Except DbError α) :=
  (m.run conn).run

def liftExcept {Conn : Type} (e : Except DbError α) : RepoM Conn α :=
  fun _ => ExceptT.mk (pure e)

def getOrThrow {Conn : Type} (err : DbError) (m : RepoM Conn (Option α)) : RepoM Conn α := do
  match ← m with
  | some v => pure v
  | none   => throw err

/-- Execute a typed `Query` and decode every returned row. -/
def fetchRows {d : Dialect} {Conn : Type} [SqlConnection d Conn]
    {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols) : RepoM Conn (Array (Row scope cols)) := do
  let conn ← read
  let rendered := toSql q
  let rawRows ← liftExcept (← SqlConnection.queryRaw (d := d) conn rendered)
  let mut out : Array (Row scope cols) := #[]
  for raw in rawRows do
    match decodeRow scope cols raw with
    | .ok r    => out := out.push r
    | .error e => throw (.decodeError { column := "*", message := e })
  pure out

/-- Execute a typed `Query` and map each decoded `Row` into a domain value. -/
def fetchAs {d : Dialect} {Conn : Type} [SqlConnection d Conn]
    {scope : Scope d} {cols : List (ColRef scope)}
    (f : Row scope cols → α) (q : Query d scope cols) : RepoM Conn (Array α) := do
  let rows ← fetchRows q
  pure (rows.map f)

/-- Execute a typed `Query` and return the first row, if any. -/
def fetchOne? {d : Dialect} {Conn : Type} [SqlConnection d Conn]
    {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols) : RepoM Conn (Option (Row scope cols)) := do
  let rows ← fetchRows (q.limit 1)
  pure rows[0]?

/-- Execute an `ExprQuery` (computed projections / JSON / window functions). -/
def fetchExprRows {d : Dialect} {Conn : Type} [SqlConnection d Conn]
    {scope : Scope d} {items : List (SelectItem d scope)}
    (q : ExprQuery d scope items) : RepoM Conn (Array (ExprRow scope items)) := do
  let conn ← read
  let rendered := exprQueryToSql q
  let rawRows ← liftExcept (← SqlConnection.queryRaw (d := d) conn rendered)
  let mut out : Array (ExprRow scope items) := #[]
  for raw in rawRows do
    match decodeExprRow scope items raw with
    | .ok r    => out := out.push r
    | .error e => throw (.decodeError { column := "*", message := e })
  pure out

/-- Execute a `GroupedQuery` (`GROUP BY` / `HAVING`). -/
def fetchGroupedRows {d : Dialect} {Conn : Type} [SqlConnection d Conn]
    {scope : Scope d} {keys : List (ColRef scope)} {items : List (AggItem d scope keys)}
    (q : GroupedQuery d scope keys items) : RepoM Conn (Array (AggRow scope keys items)) := do
  let conn ← read
  let rendered := groupedToSql q
  let rawRows ← liftExcept (← SqlConnection.queryRaw (d := d) conn rendered)
  let mut out : Array (AggRow scope keys items) := #[]
  for raw in rawRows do
    match decodeAggRow scope keys items raw with
    | .ok r    => out := out.push r
    | .error e => throw (.decodeError { column := "*", message := e })
  pure out

/-- Execute an `INSERT` without `RETURNING`, returning the affected row count. -/
def insertOne {d : Dialect} {Conn : Type} [SqlConnection d Conn]
    {t : Table d} (q : InsertQuery d t []) : RepoM Conn Nat := do
  let conn ← read
  liftExcept (← SqlConnection.execRaw (d := d) conn (insertToSql q))

/-- Execute an `INSERT ... RETURNING` and decode the returned rows. -/
def insertReturning {d : Dialect} {Conn : Type} [SqlConnection d Conn]
    {t : Table d} {ret : List t.Col} (q : InsertQuery d t ret) :
    RepoM Conn (Array (TableRow t ret)) := do
  let conn ← read
  let rawRows ← liftExcept (← SqlConnection.queryRaw (d := d) conn (insertToSql q))
  let mut out : Array (TableRow t ret) := #[]
  for raw in rawRows do
    match decodeTableRow t ret raw with
    | .ok r    => out := out.push r
    | .error e => throw (.decodeError { column := "*", message := e })
  pure out

/-- Execute an `UPDATE` statement and return the affected row count. -/
def updateWhere {d : Dialect} {Conn : Type} [SqlConnection d Conn]
    {t : Table d} (q : UpdateQuery d t []) : RepoM Conn Nat := do
  let conn ← read
  liftExcept (← SqlConnection.execRaw (d := d) conn (updateToSql q))

/-- Execute a `DELETE` statement and return the affected row count. -/
def deleteWhere {d : Dialect} {Conn : Type} [SqlConnection d Conn]
    {t : Table d} (q : DeleteQuery d t []) : RepoM Conn Nat := do
  let conn ← read
  liftExcept (← SqlConnection.execRaw (d := d) conn (deleteToSql q))

/-- Run an action inside a database transaction (auto-commits on `.ok`, rolls back on `.error`). -/
def withTransaction {d : Dialect} {Conn : Type} [SqlTransactional d Conn]
    (action : RepoM Conn α) : RepoM Conn α := do
  let conn ← read
  liftExcept (← SqlTransactional.beginTx (d := d) conn)
  let res ← (action.run conn).run
  match res with
  | .ok v =>
    liftExcept (← SqlTransactional.commit (d := d) conn)
    pure v
  | .error e =>
    let _ ← SqlTransactional.rollback (d := d) conn
    throw e

/-- Run an action inside a named savepoint (releases on `.ok`, rolls back to savepoint on `.error`). -/
def withSavepoint {d : Dialect} {Conn : Type} [SqlTransactional d Conn]
    (name : String) (action : RepoM Conn α) : RepoM Conn α := do
  let conn ← read
  liftExcept (← SqlTransactional.savepoint (d := d) conn name)
  let res ← (action.run conn).run
  match res with
  | .ok v =>
    liftExcept (← SqlTransactional.releaseSavepoint (d := d) conn name)
    pure v
  | .error e =>
    let _ ← SqlTransactional.rollbackToSavepoint (d := d) conn name
    throw e

end Repo

end Codd.Repo
