import Lean
import Codd.Sql.Fluent

namespace Codd.Sql.Macro

open Lean

/--
Converts a column identifier in SQL macro syntax into either:
- a single-table column ref (`id` → `Codd.Sql.col .id`), or
- a qualified alias column ref (`u.id` → `Codd.Sql.colOf "u" .id`).
-/
private def expandSqlColOn (tbl? : Option (TSyntax `term)) (c : Ident) : MacroM (TSyntax `term) := do
  match c.getId with
  | .str .anonymous colName =>
    let colId := mkIdentFrom c (.mkSimple colName)
    match tbl? with
    | some tbl => `(Codd.Core.Table.col $tbl .$colId)
    | none     => `(Codd.Sql.col .$colId)
  | .str (.str .anonymous aliasName) colName =>
    let aliasLit := Syntax.mkStrLit aliasName
    let colId := mkIdentFrom c (.mkSimple colName)
    `(Codd.Sql.colOf $aliasLit .$colId)
  | _ =>
    Macro.throwErrorAt c s!"expected column name (e.g. `id` or `u.id`), got `{c.getId}`"

private def expandSelectColOn (tbl : TSyntax `term) (c : Ident) : MacroM (TSyntax `term) := do
  match c.getId with
  | .str .anonymous colName =>
    let colId := mkIdentFrom c (.mkSimple colName)
    `(Codd.Core.ColRef.ofSingle (t := $tbl) .$colId)
  | .str (.str .anonymous aliasName) colName =>
    let aliasLit := Syntax.mkStrLit aliasName
    let colId := mkIdentFrom c (.mkSimple colName)
    `(Codd.Core.colRef $aliasLit .$colId)
  | _ =>
    Macro.throwErrorAt c s!"expected column name (e.g. `id` or `u.id`), got `{c.getId}`"

declare_syntax_cat sqlExpr

-- Atoms & literals
syntax ident                                    : sqlExpr
syntax "$(" term ")"                            : sqlExpr
syntax "(" sqlExpr ")"                          : sqlExpr
syntax "int(" term ")"                          : sqlExpr
syntax "text(" term ")"                         : sqlExpr
syntax "bool(" term ")"                         : sqlExpr
syntax "COALESCE(" sqlExpr ", " sqlExpr ")"     : sqlExpr
syntax "JSON_VALUE(" sqlExpr ", " str ")"       : sqlExpr
syntax "JSON_QUERY(" sqlExpr ", " str ")"       : sqlExpr
syntax "JSON_EXISTS(" sqlExpr ", " str ")"      : sqlExpr

-- Arithmetic
syntax:65 sqlExpr:65 " + " sqlExpr:66           : sqlExpr
syntax:65 sqlExpr:65 " - " sqlExpr:66           : sqlExpr
syntax:70 sqlExpr:70 " * " sqlExpr:71           : sqlExpr
syntax:70 sqlExpr:70 " / " sqlExpr:71           : sqlExpr

-- Comparisons & NULL predicates
syntax:50 sqlExpr:51 " = " sqlExpr:51                 : sqlExpr
syntax:50 sqlExpr:51 " <> " sqlExpr:51                : sqlExpr
syntax:50 sqlExpr:51 " < " sqlExpr:51                 : sqlExpr
syntax:50 sqlExpr:51 " <= " sqlExpr:51                : sqlExpr
syntax:50 sqlExpr:51 " > " sqlExpr:51                 : sqlExpr
syntax:50 sqlExpr:51 " >= " sqlExpr:51                : sqlExpr
syntax:50 sqlExpr:51 " LIKE " sqlExpr:51              : sqlExpr
syntax:50 sqlExpr:51 " ILIKE " sqlExpr:51             : sqlExpr
syntax:50 sqlExpr:51 " IS " "DISTINCT " "FROM " sqlExpr:51  : sqlExpr
syntax:55 sqlExpr:55 " IS " "NULL"                          : sqlExpr
syntax:55 sqlExpr:55 " IS " "NOT " "NULL"                   : sqlExpr

-- Boolean connectives
syntax:40 "NOT " sqlExpr:40                     : sqlExpr
syntax:35 sqlExpr:35 " AND " sqlExpr:36         : sqlExpr
syntax:30 sqlExpr:30 " OR " sqlExpr:31          : sqlExpr

-- Top-level SQL terms
syntax "SQL_EXPR(" sqlExpr ")" : term
syntax "SQL_EXPR_ON(" term ", " sqlExpr ")" : term
syntax "SELECT " ident,+ " FROM " term (" WHERE " sqlExpr)? (" LIMIT " num)? : term
syntax "SELECT " "DISTINCT " ident,+ " FROM " term (" WHERE " sqlExpr)? (" LIMIT " num)? : term
syntax "DELETE " "FROM " term " WHERE " sqlExpr : term

macro_rules
  | `(SQL_EXPR($c:ident))                  => expandSqlColOn none c
  | `(SQL_EXPR($($e:term)))                => pure e
  | `(SQL_EXPR(($e)))                      => `(SQL_EXPR($e))
  | `(SQL_EXPR(int($v)))                   => `(Codd.Sql.litInt $v)
  | `(SQL_EXPR(text($v)))                  => `(Codd.Sql.litText $v)
  | `(SQL_EXPR(bool($v)))                  => `(Codd.Sql.litBool $v)
  | `(SQL_EXPR(COALESCE($a, $b)))          => `(Codd.Core.Expr.coalesce (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR(JSON_VALUE($e, $p:str)))    => `(Codd.Core.Expr.jsonValue (ok := by codd_feature) (SQL_EXPR($e)) $p)
  | `(SQL_EXPR(JSON_QUERY($e, $p:str)))    => `(Codd.Core.Expr.jsonQuery (ok := by codd_feature) (SQL_EXPR($e)) $p)
  | `(SQL_EXPR(JSON_EXISTS($e, $p:str)))   => `(Codd.Core.Expr.jsonExists (ok := by codd_feature) (SQL_EXPR($e)) $p)
  | `(SQL_EXPR($a + $b))                   => `(Codd.Core.Expr.add (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a - $b))                   => `(Codd.Core.Expr.sub (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a * $b))                   => `(Codd.Core.Expr.mul (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a / $b))                   => `(Codd.Core.Expr.div (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a = $b))                   => `(Codd.Core.Expr.eq (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a <> $b))                  => `(Codd.Core.Expr.neq (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a < $b))                   => `(Codd.Core.Expr.lt (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a <= $b))                  => `(Codd.Core.Expr.le (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a > $b))                   => `(Codd.Core.Expr.gt (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a >= $b))                  => `(Codd.Core.Expr.ge (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a LIKE $b))                => `(Codd.Core.Expr.like (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a ILIKE $b))               => `(Codd.Core.Expr.ilike (ok := by codd_feature) (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a IS DISTINCT FROM $b))    => `(Codd.Core.Expr.isDistinctFrom (ok := by codd_feature) (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a IS NULL))                => `(Codd.Core.Expr.isNull (SQL_EXPR($a)))
  | `(SQL_EXPR($a IS NOT NULL))            => `(Codd.Core.Expr.isNotNull (SQL_EXPR($a)))
  | `(SQL_EXPR(NOT $a))                    => `(Codd.Core.Expr.not (SQL_EXPR($a)))
  | `(SQL_EXPR($a AND $b))                 => `(Codd.Core.Expr.and (SQL_EXPR($a)) (SQL_EXPR($b)))
  | `(SQL_EXPR($a OR $b))                  => `(Codd.Core.Expr.or (SQL_EXPR($a)) (SQL_EXPR($b)))

  -- Table-scoped expression expansion used by SELECT / DELETE
  | `(SQL_EXPR_ON($tbl, $c:ident))                  => expandSqlColOn (some tbl) c
  | `(SQL_EXPR_ON($_tbl, $($e:term)))               => pure e
  | `(SQL_EXPR_ON($tbl, ($e)))                      => `(SQL_EXPR_ON($tbl, $e))
  | `(SQL_EXPR_ON($_tbl, int($v)))                  => `(Codd.Sql.litInt $v)
  | `(SQL_EXPR_ON($_tbl, text($v)))                 => `(Codd.Sql.litText $v)
  | `(SQL_EXPR_ON($_tbl, bool($v)))                 => `(Codd.Sql.litBool $v)
  | `(SQL_EXPR_ON($tbl, COALESCE($a, $b)))          => `(Codd.Core.Expr.coalesce (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, JSON_VALUE($e, $p:str)))    => `(Codd.Core.Expr.jsonValue (ok := by codd_feature) (SQL_EXPR_ON($tbl, $e)) $p)
  | `(SQL_EXPR_ON($tbl, JSON_QUERY($e, $p:str)))    => `(Codd.Core.Expr.jsonQuery (ok := by codd_feature) (SQL_EXPR_ON($tbl, $e)) $p)
  | `(SQL_EXPR_ON($tbl, JSON_EXISTS($e, $p:str)))   => `(Codd.Core.Expr.jsonExists (ok := by codd_feature) (SQL_EXPR_ON($tbl, $e)) $p)
  | `(SQL_EXPR_ON($tbl, $a + $b))                   => `(Codd.Core.Expr.add (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a - $b))                   => `(Codd.Core.Expr.sub (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a * $b))                   => `(Codd.Core.Expr.mul (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a / $b))                   => `(Codd.Core.Expr.div (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a = $b))                   => `(Codd.Core.Expr.eq (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a <> $b))                  => `(Codd.Core.Expr.neq (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a < $b))                   => `(Codd.Core.Expr.lt (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a <= $b))                  => `(Codd.Core.Expr.le (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a > $b))                   => `(Codd.Core.Expr.gt (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a >= $b))                  => `(Codd.Core.Expr.ge (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a LIKE $b))                => `(Codd.Core.Expr.like (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a ILIKE $b))               => `(Codd.Core.Expr.ilike (ok := by codd_feature) (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a IS DISTINCT FROM $b))    => `(Codd.Core.Expr.isDistinctFrom (ok := by codd_feature) (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a IS NULL))                => `(Codd.Core.Expr.isNull (SQL_EXPR_ON($tbl, $a)))
  | `(SQL_EXPR_ON($tbl, $a IS NOT NULL))            => `(Codd.Core.Expr.isNotNull (SQL_EXPR_ON($tbl, $a)))
  | `(SQL_EXPR_ON($tbl, NOT $a))                    => `(Codd.Core.Expr.not (SQL_EXPR_ON($tbl, $a)))
  | `(SQL_EXPR_ON($tbl, $a AND $b))                 => `(Codd.Core.Expr.and (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))
  | `(SQL_EXPR_ON($tbl, $a OR $b))                  => `(Codd.Core.Expr.or (SQL_EXPR_ON($tbl, $a)) (SQL_EXPR_ON($tbl, $b)))

  | `(SELECT $cs,* FROM $tbl $[WHERE $w]? $[LIMIT $lim]?) => do
      let refStx ← cs.getElems.mapM (expandSelectColOn tbl)
      let mut q ← `((Codd.Sql.from_ $tbl) |>.select [ $refStx,* ])
      if let some wExpr := w then
        q ← `($q |>.whereExpr (SQL_EXPR_ON($tbl, $wExpr)))
      if let some limNum := lim then
        q ← `($q |>.limit $limNum)
      pure q

  | `(SELECT DISTINCT $cs,* FROM $tbl $[WHERE $w]? $[LIMIT $lim]?) => do
      let refStx ← cs.getElems.mapM (expandSelectColOn tbl)
      let mut q ← `((Codd.Sql.from_ $tbl) |>.select [ $refStx,* ] |>.distinct)
      if let some wExpr := w then
        q ← `($q |>.whereExpr (SQL_EXPR_ON($tbl, $wExpr)))
      if let some limNum := lim then
        q ← `($q |>.limit $limNum)
      pure q

  | `(DELETE FROM $tbl WHERE $w) =>
      `(Codd.Sql.deleteFrom $tbl (whereClause := some (SQL_EXPR_ON($tbl, $w))))

end Codd.Sql.Macro
