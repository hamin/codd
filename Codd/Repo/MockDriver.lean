import Codd.Repo.Driver

namespace Codd.Repo

open Codd.Core Codd.Sql

/-- Recorded event on a `MockConn` for deterministic unit testing of `Codd.Repo`. -/
inductive MockEvent (d : Dialect) where
  | query (rendered : RenderedSql d)
  | exec  (rendered : RenderedSql d)
  | beginTx
  | commit
  | rollback
  | savepoint (name : String)
  | releaseSavepoint (name : String)
  | rollbackToSavepoint (name : String)

/-- In-memory recording & stub connection for testing `Repo` logic with zero DB setup. -/
structure MockConn (d : Dialect) where
  events      : IO.Ref (Array (MockEvent d))
  queuedRows  : IO.Ref (List (Array (List d.Wire)))
  queuedCount : IO.Ref Nat

namespace MockConn

def create (d : Dialect) (responses : List (Array (List d.Wire)) := [])
    (defaultAffected : Nat := 1) : IO (MockConn d) := do
  let events ← IO.mkRef #[]
  let queuedRows ← IO.mkRef responses
  let queuedCount ← IO.mkRef defaultAffected
  pure { events, queuedRows, queuedCount }

def getEvents {d : Dialect} (c : MockConn d) : IO (Array (MockEvent d)) :=
  c.events.get

end MockConn

instance {d : Dialect} : SqlConnection d (MockConn d) where
  queryRaw conn r := do
    conn.events.modify fun es => es.push (.query r)
    let q ← conn.queuedRows.get
    match q with
    | rows :: rest =>
      conn.queuedRows.set rest
      pure (.ok rows)
    | [] => pure (.ok #[])
  execRaw conn r := do
    conn.events.modify fun es => es.push (.exec r)
    let n ← conn.queuedCount.get
    pure (.ok n)
  close _ := pure ()

instance {d : Dialect} : SqlTransactional d (MockConn d) where
  beginTx conn := do
    conn.events.modify fun es => es.push .beginTx
    pure (.ok ())
  commit conn := do
    conn.events.modify fun es => es.push .commit
    pure (.ok ())
  rollback conn := do
    conn.events.modify fun es => es.push .rollback
    pure (.ok ())
  savepoint conn name := do
    conn.events.modify fun es => es.push (.savepoint name)
    pure (.ok ())
  releaseSavepoint conn name := do
    conn.events.modify fun es => es.push (.releaseSavepoint name)
    pure (.ok ())
  rollbackToSavepoint conn name := do
    conn.events.modify fun es => es.push (.rollbackToSavepoint name)
    pure (.ok ())

end Codd.Repo
