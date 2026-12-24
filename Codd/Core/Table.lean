import Codd.Core.Dialect

namespace Codd.Core

/-- Declarative schema metadata attached to each column (used by DML, `def_table`, and drift checks). -/
structure ColMeta where
  isPk        : Bool := false
  isGenerated : Bool := false
  hasDefault  : Bool := false
  isUnique    : Bool := false
  fkTarget    : Option String := none
  checkSql    : Option String := none
  deriving DecidableEq, Repr, BEq

/--
A statically typed SQL table definition parameterized by a `Dialect`.
Column names are represented by a closed `inductive` type `Col`—never raw strings.
-/
structure Table (d : Dialect) where
  name    : String
  Col     : Type
  decEq   : DecidableEq Col
  reprCol : Repr Col
  allCols : List Col
  colTy   : Col → ColTy d
  colSql  : Col → String
  colMeta : Col → ColMeta := fun _ => {}

attribute [instance] Table.decEq
attribute [instance] Table.reprCol

namespace Table

/-- Columns that are required on `INSERT` (not generated, no default, not nullable). -/
def requiredInsertCols {d : Dialect} (t : Table d) : List t.Col :=
  t.allCols.filter fun c =>
    let m := t.colMeta c
    !m.isGenerated && !m.hasDefault && !(t.colTy c).nullable

/-- Columns that are primary keys. -/
def pkCols {d : Dialect} (t : Table d) : List t.Col :=
  t.allCols.filter fun c => (t.colMeta c).isPk

end Table

end Codd.Core
