import Codd.Sql.IR
import Codd.Repo.Error

namespace Codd.Repo

open Codd.Core Codd.Sql

/--
Transport-agnostic SQL connection interface parameterized by a pure `Dialect`.
Implemented by C FFI drivers (`libsqlite3`, `libpq`), mock drivers, and future
pure-Lean wire-protocol drivers (PostgreSQL v3, MySQL, etc.) with zero changes
to application queries, codecs, or repositories.
-/
class SqlConnection (d : outParam Dialect) (Conn : Type) where
  queryRaw : Conn → RenderedSql d → IO (Except DbError (Array (List d.Wire)))
  execRaw  : Conn → RenderedSql d → IO (Except DbError Nat)
  close    : Conn → IO Unit

/-- Transaction & savepoint capabilities for a `SqlConnection`. -/
class SqlTransactional (d : outParam Dialect) (Conn : Type) extends SqlConnection d Conn where
  beginTx             : Conn → IO (Except DbError Unit)
  commit              : Conn → IO (Except DbError Unit)
  rollback            : Conn → IO (Except DbError Unit)
  savepoint           : Conn → String → IO (Except DbError Unit)
  releaseSavepoint    : Conn → String → IO (Except DbError Unit)
  rollbackToSavepoint : Conn → String → IO (Except DbError Unit)

/-- Connection pool abstraction returning scoped `Conn` handles. -/
class SqlPool (d : Dialect) (Pool : Type) (Conn : outParam Type) where
  withConn : Pool → (Conn → IO (Except DbError α)) → IO (Except DbError α)

end Codd.Repo
