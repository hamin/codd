import Codd.Dialect.Sqlite
import Codd.Repo

namespace Codd.Driver.Sqlite

open Codd.Core Codd.Dialect Codd.Sql Codd.Repo

private opaque SqliteConnPointed : NonemptyType
def SqliteConn : Type := SqliteConnPointed.type
instance : Nonempty SqliteConn := SqliteConnPointed.property

private opaque SqliteStmtPointed : NonemptyType
def SqliteStmt : Type := SqliteStmtPointed.type
instance : Nonempty SqliteStmt := SqliteStmtPointed.property

@[extern "codd_sqlite_open"]
opaque openRaw (path : @& String) : IO SqliteConn

@[extern "codd_sqlite_close"]
opaque closeRaw (conn : @& SqliteConn) : IO Unit

@[extern "codd_sqlite_last_errcode"]
opaque lastErrcode (conn : @& SqliteConn) : IO UInt32

@[extern "codd_sqlite_last_errmsg"]
opaque lastErrmsg (conn : @& SqliteConn) : IO String

@[extern "codd_sqlite_changes"]
opaque changes (conn : @& SqliteConn) : IO UInt32

@[extern "codd_sqlite_prepare"]
opaque prepareRaw (conn : @& SqliteConn) (sql : @& String) : IO SqliteStmt

@[extern "codd_sqlite_finalize"]
opaque finalizeRaw (stmt : @& SqliteStmt) : IO Unit

@[extern "codd_sqlite_bind_int64"]
opaque bindInt64 (stmt : @& SqliteStmt) (idx : UInt32) (val : Int64) : IO UInt32

@[extern "codd_sqlite_bind_double"]
opaque bindDouble (stmt : @& SqliteStmt) (idx : UInt32) (val : Float) : IO UInt32

@[extern "codd_sqlite_bind_text"]
opaque bindText (stmt : @& SqliteStmt) (val : @& String) (idx : UInt32) : IO UInt32

@[extern "codd_sqlite_bind_blob"]
opaque bindBlob (stmt : @& SqliteStmt) (val : @& ByteArray) (idx : UInt32) : IO UInt32

@[extern "codd_sqlite_bind_null"]
opaque bindNull (stmt : @& SqliteStmt) (idx : UInt32) : IO UInt32

@[extern "codd_sqlite_step"]
opaque stepRaw (stmt : @& SqliteStmt) : IO UInt32

@[extern "codd_sqlite_col_count"]
opaque colCount (stmt : @& SqliteStmt) : IO UInt32

@[extern "codd_sqlite_col_type"]
opaque colType (stmt : @& SqliteStmt) (idx : UInt32) : IO UInt32

@[extern "codd_sqlite_col_int64"]
opaque colInt64 (stmt : @& SqliteStmt) (idx : UInt32) : IO Int64

@[extern "codd_sqlite_col_double"]
opaque colDouble (stmt : @& SqliteStmt) (idx : UInt32) : IO Float

@[extern "codd_sqlite_col_text"]
opaque colText (stmt : @& SqliteStmt) (idx : UInt32) : IO String

@[extern "codd_sqlite_col_blob"]
opaque colBlob (stmt : @& SqliteStmt) (idx : UInt32) : IO ByteArray

-- SQLite result codes
private def SQLITE_ROW  : UInt32 := 100
private def SQLITE_DONE : UInt32 := 101

-- SQLite extended constraint codes
private def SQLITE_CONSTRAINT_CHECK      : UInt32 := 275
private def SQLITE_CONSTRAINT_FOREIGNKEY : UInt32 := 787
private def SQLITE_CONSTRAINT_NOTNULL    : UInt32 := 1299
private def SQLITE_CONSTRAINT_PRIMARYKEY : UInt32 := 1555
private def SQLITE_CONSTRAINT_UNIQUE     : UInt32 := 2067

-- SQLite column types
private def SQLITE_INTEGER : UInt32 := 1
private def SQLITE_FLOAT   : UInt32 := 2
private def SQLITE_TEXT    : UInt32 := 3
private def SQLITE_BLOB    : UInt32 := 4

private def mapSqliteError (code : UInt32) (msg : String) : DbError :=
  if code == SQLITE_CONSTRAINT_UNIQUE || code == SQLITE_CONSTRAINT_PRIMARYKEY then
    .uniqueViolation "sqlite_unique" msg
  else if code == SQLITE_CONSTRAINT_FOREIGNKEY then
    .foreignKeyViolation "sqlite_fk" msg
  else if code == SQLITE_CONSTRAINT_CHECK then
    .checkViolation "sqlite_check" msg
  else if code == SQLITE_CONSTRAINT_NOTNULL then
    .notNullViolation msg
  else
    .driverError s!"SQLite error ({code}): {msg}"

private def bindParams (stmt : SqliteStmt) (params : Array SqliteWire) : IO (Except DbError Unit) := do
  let mut i : Nat := 0
  for p in params do
    i := i + 1
    let idx := UInt32.ofNat i
    let rc ← match p with
      | .integer v => bindInt64 stmt idx (Int64.ofInt v)
      | .real v    => bindDouble stmt idx v
      | .text v    => bindText stmt v idx
      | .blob v    => bindBlob stmt v idx
      | .null      => bindNull stmt idx
    if rc != 0 then
      return .error (.driverError s!"SQLite bind failed at parameter {i} (rc={rc})")
  pure (.ok ())

private def readRow (stmt : SqliteStmt) (ncols : Nat) : IO (List SqliteWire) := do
  let mut cells : Array SqliteWire := Array.mkEmpty ncols
  for i in [:ncols] do
    let idx := UInt32.ofNat i
    let t ← colType stmt idx
    let cell ←
      if t == SQLITE_INTEGER then
        let v ← colInt64 stmt idx
        pure (SqliteWire.integer v.toInt)
      else if t == SQLITE_FLOAT then
        let v ← colDouble stmt idx
        pure (SqliteWire.real v)
      else if t == SQLITE_TEXT then
        let v ← colText stmt idx
        pure (SqliteWire.text v)
      else if t == SQLITE_BLOB then
        let v ← colBlob stmt idx
        pure (SqliteWire.blob v)
      else
        pure SqliteWire.null
    cells := cells.push cell
  pure cells.toList

/-- Open a SQLite database (`":memory:"` or file path) with foreign keys enabled. -/
def openDb (path : String) : IO (Except DbError SqliteConn) := do
  try
    let conn ← openRaw path
    let stmt ← prepareRaw conn "PRAGMA foreign_keys = ON;"
    let _ ← stepRaw stmt
    finalizeRaw stmt
    pure (.ok conn)
  catch e =>
    pure (.error (.driverError (toString e)))

/-- Execute raw DDL/SQL statement (e.g. `CREATE TABLE`). -/
def execSql (conn : SqliteConn) (sql : String) (params : Array SqliteWire := #[]) :
    IO (Except DbError Nat) := do
  try
    let stmt ← prepareRaw conn sql
    match ← bindParams stmt params with
    | .error err =>
      finalizeRaw stmt
      return .error err
    | .ok () =>
      let rc ← stepRaw stmt
      finalizeRaw stmt
      if rc == SQLITE_DONE || rc == SQLITE_ROW then
        let n ← changes conn
        pure (.ok n.toNat)
      else
        let code ← lastErrcode conn
        let msg ← lastErrmsg conn
        pure (.error (mapSqliteError code msg))
  catch e =>
    let code ← lastErrcode conn
    let msg ← lastErrmsg conn
    if code != 0 then pure (.error (mapSqliteError code msg))
    else pure (.error (.driverError (toString e)))

/-- Execute a parameterized query and return all decoded `SqliteWire` rows. -/
def querySql (conn : SqliteConn) (sql : String) (params : Array SqliteWire := #[]) :
    IO (Except DbError (Array (List SqliteWire))) := do
  try
    let stmt ← prepareRaw conn sql
    match ← bindParams stmt params with
    | .error err =>
      finalizeRaw stmt
      return .error err
    | .ok () =>
      let ncols := (← colCount stmt).toNat
      let mut rows : Array (List SqliteWire) := #[]
      let mut done := false
      let mut errOpt : Option DbError := none
      while !done do
        let rc ← stepRaw stmt
        if rc == SQLITE_ROW then
          let row ← readRow stmt ncols
          rows := rows.push row
        else if rc == SQLITE_DONE then
          done := true
        else
          let code ← lastErrcode conn
          let msg ← lastErrmsg conn
          errOpt := some (mapSqliteError code msg)
          done := true
      finalizeRaw stmt
      match errOpt with
      | some err => pure (.error err)
      | none     => pure (.ok rows)
  catch e =>
    let code ← lastErrcode conn
    let msg ← lastErrmsg conn
    if code != 0 then pure (.error (mapSqliteError code msg))
    else pure (.error (.driverError (toString e)))

/-- Fetch live column metadata via `PRAGMA table_info` for schema-drift checks. -/
def tableInfo (conn : SqliteConn) (tableName : String) :
    IO (Except DbError (List Schema.LiveColInfo)) := do
  let escaped := tableName.replace "\"" "\"\""
  match ← querySql conn s!"PRAGMA table_info(\"{escaped}\");" with
  | .error e => pure (.error e)
  | .ok rows =>
    let mut cols : Array Schema.LiveColInfo := #[]
    for r in rows do
      -- PRAGMA table_info columns: cid, name, type, notnull, dflt_value, pk
      match r with
      | _ :: .text name :: .text sqlType :: .integer notNull :: _ :: .integer pk :: _ =>
        cols := cols.push {
          name := name
          sqlType := sqlType
          nullable := (notNull == 0) && (pk == 0)
          isPk := (pk != 0)
        }
      | _ => pure ()
    pure (.ok cols.toList)

instance : SqlConnection Codd.Dialect.Sqlite SqliteConn where
  queryRaw conn r := querySql conn r.sql r.params
  execRaw  conn r := execSql conn r.sql r.params
  close    conn   := closeRaw conn

instance : SqlTransactional Codd.Dialect.Sqlite SqliteConn where
  beginTx conn := do
    match ← execSql conn "BEGIN TRANSACTION;" with
    | .ok _    => pure (.ok ())
    | .error e => pure (.error e)
  commit conn := do
    match ← execSql conn "COMMIT;" with
    | .ok _    => pure (.ok ())
    | .error e => pure (.error e)
  rollback conn := do
    match ← execSql conn "ROLLBACK;" with
    | .ok _    => pure (.ok ())
    | .error e => pure (.error e)
  savepoint conn name := do
    match ← execSql conn s!"SAVEPOINT \"{name.replace "\"" "\"\""}\";" with
    | .ok _    => pure (.ok ())
    | .error e => pure (.error e)
  releaseSavepoint conn name := do
    match ← execSql conn s!"RELEASE SAVEPOINT \"{name.replace "\"" "\"\""}\";" with
    | .ok _    => pure (.ok ())
    | .error e => pure (.error e)
  rollbackToSavepoint conn name := do
    match ← execSql conn s!"ROLLBACK TO SAVEPOINT \"{name.replace "\"" "\"\""}\";" with
    | .ok _    => pure (.ok ())
    | .error e => pure (.error e)

/-- Simple scoped connection pool for SQLite. -/
structure SqlitePool where
  path : String

instance : SqlPool Codd.Dialect.Sqlite SqlitePool SqliteConn where
  withConn pool f := do
    match ← openDb pool.path with
    | .error e => pure (.error e)
    | .ok conn =>
      let res ← f conn
      closeRaw conn
      pure res

end Codd.Driver.Sqlite
