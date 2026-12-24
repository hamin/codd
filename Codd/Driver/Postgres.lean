import Codd.Dialect.Postgres
import Codd.Repo

/-!
`Codd.Driver.Postgres` provides the `libpq` FFI implementation of
`SqlConnection Postgres`, `SqlTransactional Postgres`, and `SqlPool Postgres`.

Because `Codd.Dialect.Postgres` (including `PgTy` and `PgWire`) is 100% pure Lean,
a future pure-Lean PostgreSQL v3 wire-protocol driver can implement the exact same
`SqlConnection`/`SqlTransactional`/`SqlPool` classes with zero changes to user code.
-/

namespace Codd.Driver.Postgres

open Codd.Core Codd.Dialect Codd.Sql Codd.Repo

private opaque PgConnPointed : NonemptyType
def PgConn : Type := PgConnPointed.type
instance : Nonempty PgConn := PgConnPointed.property

private opaque PgResPointed : NonemptyType
def PgRes : Type := PgResPointed.type
instance : Nonempty PgRes := PgResPointed.property

@[extern "codd_pg_connect"]
opaque connectRaw (conninfo : @& String) : IO PgConn

@[extern "codd_pg_close"]
opaque closeRaw (conn : @& PgConn) : IO Unit

@[extern "codd_pg_exec_params"]
opaque execParamsRaw (conn : @& PgConn) (sql : @& String)
    (oids : @& Array UInt32) (isNulls : @& Array UInt32) (vals : @& Array String) : IO PgRes

@[extern "codd_pg_res_clear"]
opaque resClear (res : @& PgRes) : IO Unit

@[extern "codd_pg_res_ok"]
opaque resOk (res : @& PgRes) : IO Bool

@[extern "codd_pg_res_sqlstate"]
opaque resSqlState (res : @& PgRes) : IO String

@[extern "codd_pg_res_constraint"]
opaque resConstraint (res : @& PgRes) : IO String

@[extern "codd_pg_res_errmsg"]
opaque resErrmsg (res : @& PgRes) : IO String

@[extern "codd_pg_res_ntuples"]
opaque resNTuples (res : @& PgRes) : IO UInt32

@[extern "codd_pg_res_nfields"]
opaque resNFields (res : @& PgRes) : IO UInt32

@[extern "codd_pg_res_cmd_tuples"]
opaque resCmdTuples (res : @& PgRes) : IO String

@[extern "codd_pg_res_isnull"]
opaque resIsNull (res : @& PgRes) (row col : UInt32) : IO Bool

@[extern "codd_pg_res_ftype"]
opaque resFType (res : @& PgRes) (col : UInt32) : IO UInt32

@[extern "codd_pg_res_getvalue"]
opaque resGetValue (res : @& PgRes) (row col : UInt32) : IO String

/-- Map PostgreSQL SQLSTATE codes into structured `DbError` values. -/
def mapSqlState (sqlstate constraintName detail : String) : DbError :=
  match sqlstate with
  | "23505" => .uniqueViolation constraintName detail
  | "23503" => .foreignKeyViolation constraintName detail
  | "23514" => .checkViolation constraintName detail
  | "23502" => .notNullViolation constraintName
  | _       => .driverError s!"PostgreSQL error ({sqlstate}): {detail}"

private def unpackParams (params : Array PgWire) : Array UInt32 × Array UInt32 × Array String := Id.run do
  let mut oids : Array UInt32 := Array.mkEmpty params.size
  let mut nulls : Array UInt32 := Array.mkEmpty params.size
  let mut vals : Array String := Array.mkEmpty params.size
  for p in params do
    match p with
    | .text oid s =>
      oids := oids.push oid
      nulls := nulls.push 0
      vals := vals.push s
    | .binary oid bs =>
      oids := oids.push oid
      nulls := nulls.push 0
      vals := vals.push (String.fromUTF8! bs)
    | .null oid =>
      oids := oids.push oid
      nulls := nulls.push 1
      vals := vals.push ""
  (oids, nulls, vals)

def connect (conninfo : String) : IO (Except DbError PgConn) := do
  try
    let conn ← connectRaw conninfo
    pure (.ok conn)
  catch e =>
    pure (.error (.driverError (toString e)))

def querySql (conn : PgConn) (sql : String) (params : Array PgWire := #[]) :
    IO (Except DbError (Array (List PgWire))) := do
  try
    let (oids, nulls, vals) := unpackParams params
    let res ← execParamsRaw conn sql oids nulls vals
    let ok ← resOk res
    if !ok then
      let st ← resSqlState res
      let cn ← resConstraint res
      let msg ← resErrmsg res
      resClear res
      return .error (mapSqlState st cn msg)
    let nrows := (← resNTuples res).toNat
    let ncols := (← resNFields res).toNat
    let mut colOids : Array UInt32 := Array.mkEmpty ncols
    for c in [:ncols] do
      colOids := colOids.push (← resFType res (UInt32.ofNat c))
    let mut out : Array (List PgWire) := Array.mkEmpty nrows
    for r in [:nrows] do
      let mut row : Array PgWire := Array.mkEmpty ncols
      for c in [:ncols] do
        let oid := colOids[c]!
        if ← resIsNull res (UInt32.ofNat r) (UInt32.ofNat c) then
          row := row.push (.null oid)
        else
          let s ← resGetValue res (UInt32.ofNat r) (UInt32.ofNat c)
          row := row.push (.text oid s)
      out := out.push row.toList
    resClear res
    pure (.ok out)
  catch e =>
    pure (.error (.driverError (toString e)))

def execSql (conn : PgConn) (sql : String) (params : Array PgWire := #[]) :
    IO (Except DbError Nat) := do
  try
    let (oids, nulls, vals) := unpackParams params
    let res ← execParamsRaw conn sql oids nulls vals
    let ok ← resOk res
    if !ok then
      let st ← resSqlState res
      let cn ← resConstraint res
      let msg ← resErrmsg res
      resClear res
      return .error (mapSqlState st cn msg)
    let countStr ← resCmdTuples res
    resClear res
    pure (.ok (countStr.toNat?.getD 0))
  catch e =>
    pure (.error (.driverError (toString e)))

instance : SqlConnection Codd.Dialect.Postgres PgConn where
  queryRaw conn r := querySql conn r.sql r.params
  execRaw  conn r := execSql conn r.sql r.params
  close    conn   := closeRaw conn

instance : SqlTransactional Codd.Dialect.Postgres PgConn where
  beginTx conn := do
    match ← execSql conn "BEGIN;" with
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

structure PgPool where
  conninfo : String

instance : SqlPool Codd.Dialect.Postgres PgPool PgConn where
  withConn pool f := do
    match ← connect pool.conninfo with
    | .error e => pure (.error e)
    | .ok conn =>
      let res ← f conn
      closeRaw conn
      pure res

end Codd.Driver.Postgres
