import Lean
import Codd.Core
import Codd.Codec

namespace Codd.Repo

open Lean

declare_syntax_cat coddColAttr
syntax "@sql(" str ")"   : coddColAttr
syntax "@nullable"       : coddColAttr
syntax "@pk"             : coddColAttr
syntax "@generated"      : coddColAttr
syntax "@default"        : coddColAttr
syntax "@unique"         : coddColAttr
syntax "@fk(" str ")"    : coddColAttr
syntax "@check(" str ")" : coddColAttr

declare_syntax_cat coddColSpec
syntax ident " : " term coddColAttr* : coddColSpec

/--
Declarative table generator macro:

```lean
def_table Users (dialect := Sqlite) (sql := "users") where
  id     : .integer @sql("id")     @pk @generated
  name   : .text    @sql("name")
  email  : .text?   @sql("email")  @unique
```

Generates:
- `inductive <Name>Col` (with `DecidableEq, Repr, BEq`)
- `def <Name> : Codd.Core.Table <Dialect>` (with `allCols`, `colTy`, `colSql`, `colMeta`)
- Column aliases `<Name>.<col>`
- `structure <Name>Record` (plain Lean record for decoded rows)
- `structure <Name>Patch` (type-safe partial update using `PatchField`)
-/
syntax "def_table " ident "(" &"dialect" " := " term ")" "(" &"sql" " := " str ")" " where" ppLine colGt coddColSpec+ : command

macro_rules
  | `(def_table $tblName:ident (dialect := $d:term) (sql := $sqlName:str) where $specs:coddColSpec*) => do
    let colTypeName := mkIdentFrom tblName (tblName.getId.appendAfter "Col")
    let recTypeName := mkIdentFrom tblName (tblName.getId.appendAfter "Record")
    let patchTypeName := mkIdentFrom tblName (tblName.getId.appendAfter "Patch")

    let mut ctorStxs : Array (TSyntax `Lean.Parser.Command.ctor) := #[]
    let mut allColRefs : Array (TSyntax `term) := #[]
    let mut tyAlts : Array (TSyntax `Lean.Parser.Term.matchAlt) := #[]
    let mut sqlAlts : Array (TSyntax `Lean.Parser.Term.matchAlt) := #[]
    let mut metaAlts : Array (TSyntax `Lean.Parser.Term.matchAlt) := #[]
    let mut aliasDefs : Array (TSyntax `command) := #[]
    let mut recBinders : Array (TSyntax `Lean.Parser.Command.structExplicitBinder) := #[]
    let mut patchBinders : Array (TSyntax `Lean.Parser.Command.structExplicitBinder) := #[]

    for spec in specs do
      match spec with
      | `(coddColSpec| $colId:ident : $tyTerm:term $attrs:coddColAttr*) =>
        let mut isNull := false
        let mut colSqlStr := colId.getId.toString
        let mut isPk := false
        let mut isGen := false
        let mut hasDef := false
        let mut isUniq := false
        let mut fkOpt : Option String := none
        let mut chkOpt : Option String := none

        for attr in attrs do
          match attr with
          | `(coddColAttr| @sql($s:str))   => colSqlStr := s.getString
          | `(coddColAttr| @nullable)      => isNull := true
          | `(coddColAttr| @pk)            => isPk := true
          | `(coddColAttr| @generated)     => isGen := true
          | `(coddColAttr| @default)       => hasDef := true
          | `(coddColAttr| @unique)        => isUniq := true
          | `(coddColAttr| @fk($s:str))    => fkOpt := some s.getString
          | `(coddColAttr| @check($s:str)) => chkOpt := some s.getString
          | _ => Macro.throwUnsupported

        let nullLit := if isNull then mkIdent `true else mkIdent `false

        let ctor ← `(Lean.Parser.Command.ctor| | $colId:ident)
        ctorStxs := ctorStxs.push ctor

        let dotRef ← `(.$colId)
        allColRefs := allColRefs.push dotRef

        let tyAlt ← `(Lean.Parser.Term.matchAltExpr| | .$colId => { base := $tyTerm, nullable := $nullLit })
        tyAlts := tyAlts.push tyAlt

        let sqlLit := Syntax.mkStrLit colSqlStr
        let sqlAlt ← `(Lean.Parser.Term.matchAltExpr| | .$colId => $sqlLit)
        sqlAlts := sqlAlts.push sqlAlt

        let pkLit   := if isPk   then mkIdent `true else mkIdent `false
        let genLit  := if isGen  then mkIdent `true else mkIdent `false
        let defLit  := if hasDef then mkIdent `true else mkIdent `false
        let uniqLit := if isUniq then mkIdent `true else mkIdent `false
        let fkStx ← match fkOpt with
          | some s => let lit := Syntax.mkStrLit s; `(some $lit)
          | none   => `(none)
        let chkStx ← match chkOpt with
          | some s => let lit := Syntax.mkStrLit s; `(some $lit)
          | none   => `(none)
        let metaAlt ← `(Lean.Parser.Term.matchAltExpr|
          | .$colId => { isPk := $pkLit, isGenerated := $genLit, hasDefault := $defLit,
                         isUnique := $uniqLit, fkTarget := $fkStx, checkSql := $chkStx })
        metaAlts := metaAlts.push metaAlt

        let qualCol := mkIdentFrom colId (tblName.getId ++ colId.getId)
        let aliasDef ← `(command| abbrev $qualCol : $colTypeName := .$colId)
        aliasDefs := aliasDefs.push aliasDef

        let recFieldTy ←
          if isNull then `(Option (($d).toLean $tyTerm))
          else `(($d).toLean $tyTerm)
        let rb ← `(Lean.Parser.Command.structExplicitBinder| ($colId : $recFieldTy))
        recBinders := recBinders.push rb

        let patchFieldTy ← `(Codd.Codec.PatchField (($d).toLean $tyTerm) $nullLit)
        let pb ← `(Lean.Parser.Command.structExplicitBinder| ($colId : $patchFieldTy := .keep))
        patchBinders := patchBinders.push pb
      | _ => Macro.throwUnsupported

    let cmdInd ← `(command|
      inductive $colTypeName where
        $ctorStxs*
        deriving DecidableEq, Repr, BEq)

    let cmdTbl ← `(command|
      @[reducible] def $tblName : Codd.Core.Table $d where
        name    := $sqlName
        Col     := $colTypeName
        decEq   := inferInstance
        reprCol := inferInstance
        allCols := [ $allColRefs,* ]
        colTy   := fun $tyAlts:matchAlt*
        colSql  := fun $sqlAlts:matchAlt*
        colMeta := fun $metaAlts:matchAlt*)

    let recFieldsStx : TSyntax `Lean.Parser.Command.structFields :=
      ⟨mkNode `Lean.Parser.Command.structFields #[mkNullNode (recBinders.map (·.raw))]⟩
    let patchFieldsStx : TSyntax `Lean.Parser.Command.structFields :=
      ⟨mkNode `Lean.Parser.Command.structFields #[mkNullNode (patchBinders.map (·.raw))]⟩

    let cmdRec ← `(command|
      structure $recTypeName where
        $recFieldsStx:structFields)

    let cmdPatch ← `(command|
      structure $patchTypeName where
        $patchFieldsStx:structFields)

    let allCmds : Array (TSyntax `command) := #[cmdInd, cmdTbl] ++ aliasDefs ++ #[cmdRec, cmdPatch]
    pure <| mkNullNode (allCmds.map (·.raw))

end Codd.Repo
