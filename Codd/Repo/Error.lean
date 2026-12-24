import Codd.Codec.Basic

namespace Codd.Repo

open Codd.Codec

/-- Structured database and repository error type. -/
inductive DbError where
  | notFound            (entity : String)
  | uniqueViolation     (constraint : String) (detail : String := "")
  | foreignKeyViolation (constraint : String) (detail : String := "")
  | checkViolation      (constraint : String) (detail : String := "")
  | notNullViolation    (column : String)
  | decodeError         (err : DecodeError)
  | driverError         (message : String)
  | transactionError    (message : String)
  deriving Repr

instance : ToString DbError where
  toString
    | .notFound e                 => s!"DbError.notFound({e})"
    | .uniqueViolation c d        => s!"DbError.uniqueViolation({c}: {d})"
    | .foreignKeyViolation c d    => s!"DbError.foreignKeyViolation({c}: {d})"
    | .checkViolation c d         => s!"DbError.checkViolation({c}: {d})"
    | .notNullViolation col       => s!"DbError.notNullViolation({col})"
    | .decodeError e              => s!"DbError.decodeError({e})"
    | .driverError m              => s!"DbError.driverError({m})"
    | .transactionError m         => s!"DbError.transactionError({m})"

end Codd.Repo
