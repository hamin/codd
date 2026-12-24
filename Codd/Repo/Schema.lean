import Codd.Core

namespace Codd.Repo.Schema

open Codd.Core

/-- Live column descriptor fetched from `PRAGMA table_info` or `information_schema.columns`. -/
structure LiveColInfo where
  name     : String
  sqlType  : String
  nullable : Bool
  isPk     : Bool := false
  deriving DecidableEq, Repr, BEq

inductive SchemaDrift where
  | missingColumn (table col : String)
  | extraColumn   (table col : String)
  | nullabilityMismatch (table col : String) (expected actual : Bool)
  | typeMismatch  (table col expected actual : String)
  deriving DecidableEq, Repr, BEq

instance : ToString SchemaDrift where
  toString
    | .missingColumn t c => s!"missing column {t}.{c} in live database"
    | .extraColumn t c => s!"unexpected extra column {t}.{c} in live database"
    | .nullabilityMismatch t c e a =>
      s!"nullability mismatch on {t}.{c}: expected nullable={e}, live nullable={a}"
    | .typeMismatch t c e a =>
      s!"type mismatch on {t}.{c}: expected {e}, live {a}"

private def escapeJson (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\"" "\\\""

/-- Export a canonical JSON schema snapshot for a `Table d` (for CI schema-drift checks). -/
def toJson {d : Dialect} (t : Table d) : String :=
  let colJsons := t.allCols.map fun c =>
    let ct := t.colTy c
    let m  := t.colMeta c
    let fk := match m.fkTarget with
      | some f => s!"\"{escapeJson f}\""
      | none   => "null"
    "{" ++
      s!"\"name\":\"{escapeJson (t.colSql c)}\"," ++
      s!"\"type\":\"{escapeJson (d.typeSql ct.base)}\"," ++
      s!"\"nullable\":{ct.nullable}," ++
      s!"\"pk\":{m.isPk}," ++
      s!"\"generated\":{m.isGenerated}," ++
      s!"\"default\":{m.hasDefault}," ++
      s!"\"unique\":{m.isUnique}," ++
      s!"\"fk\":{fk}" ++
    "}"
  "{" ++
    s!"\"dialect\":\"{escapeJson d.name}\"," ++
    s!"\"table\":\"{escapeJson t.name}\"," ++
    s!"\"columns\":[{String.intercalate "," colJsons}]" ++
  "}"

/-- Compare a `Table d` definition against live database columns and return any drift items. -/
def diffColumns {d : Dialect} (t : Table d) (live : List LiveColInfo) : List SchemaDrift := Id.run do
  let mut drifts : Array SchemaDrift := #[]
  for c in t.allCols do
    let colName := t.colSql c
    let ct := t.colTy c
    match live.find? (fun l => l.name.toLower == colName.toLower) with
    | none => drifts := drifts.push (.missingColumn t.name colName)
    | some lc =>
      if lc.nullable != ct.nullable then
        drifts := drifts.push (.nullabilityMismatch t.name colName ct.nullable lc.nullable)
      let expTy := (d.typeSql ct.base).toUpper
      let actTy := lc.sqlType.toUpper
      if actTy != "" && expTy != actTy then
        drifts := drifts.push (.typeMismatch t.name colName expTy actTy)
  let expectedNames := t.allCols.map fun c => (t.colSql c).toLower
  for lc in live do
    if !expectedNames.contains lc.name.toLower then
      drifts := drifts.push (.extraColumn t.name lc.name)
  pure drifts.toList

end Codd.Repo.Schema
