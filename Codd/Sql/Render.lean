import Codd.Sql.IR

namespace Codd.Sql

open Codd.Core
open Codd.Sql.SqlM

/-! ### Expression Rendering -/

mutual

def renderExpr {d : Dialect} {scope : Scope d} {ct : ColTy d} :
    Expr d scope ct → SqlM d Unit
  | .col r => emit r.renderSql
  | .lit ct v => emitParam ct v
  | .null _ => emit "NULL"
  | @Expr.eq _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " = "; renderExpr b; emit ")"
  | @Expr.neq _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " <> "; renderExpr b; emit ")"
  | @Expr.lt _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " < "; renderExpr b; emit ")"
  | @Expr.le _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " <= "; renderExpr b; emit ")"
  | @Expr.gt _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " > "; renderExpr b; emit ")"
  | @Expr.ge _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " >= "; renderExpr b; emit ")"
  | @Expr.add _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " + "; renderExpr b; emit ")"
  | @Expr.sub _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " - "; renderExpr b; emit ")"
  | @Expr.mul _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " * "; renderExpr b; emit ")"
  | @Expr.div _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " / "; renderExpr b; emit ")"
  | .and a b => do emit "("; renderExpr a; emit " AND "; renderExpr b; emit ")"
  | .or a b => do emit "("; renderExpr a; emit " OR "; renderExpr b; emit ")"
  | .not a => do emit "(NOT "; renderExpr a; emit ")"
  | .isNull a => do emit "("; renderExpr a; emit " IS NULL)"
  | .isNotNull a => do emit "("; renderExpr a; emit " IS NOT NULL)"
  | @Expr.isDistinctFrom _ _ _ _ _ _ a b _ => do
    emit "("; renderExpr a; emit " IS DISTINCT FROM "; renderExpr b; emit ")"
  | .coalesce a b => do emit "COALESCE("; renderExpr a; emit ", "; renderExpr b; emit ")"
  | @Expr.like _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " LIKE "; renderExpr b; emit ")"
  | @Expr.ilike _ _ _ _ _ _ a b _ => do emit "("; renderExpr a; emit " ILIKE "; renderExpr b; emit ")"
  | @Expr.between _ _ _ _ _ _ x lo hi _ => do
    emit "("; renderExpr x; emit " BETWEEN "; renderExpr lo; emit " AND "; renderExpr hi; emit ")"
  | @Expr.inList _ _ _ _ x xs _ => do
    emit "("; renderExpr x; emit " IN ("
    renderExprList xs true
    emit "))"
  | .caseWhen _ branches elseExpr => do
    emit "(CASE"
    renderCaseBranches branches
    emit " ELSE "; renderExpr elseExpr; emit " END)"
  | @Expr.cast _ _ _ _ dst e _ => do
    emit "CAST("; renderExpr e; emit s!" AS {d.typeSql dst})"
  | @Expr.jsonValue _ _ _ _ _ e path _ => do
    if d.name == "SQLite" then
      emit "json_extract("; renderExpr e; emit ", "
      emitParam ⟨d.textTy, false⟩ (d.textVal path)
      emit ")"
    else
      emit "JSON_VALUE("; renderExpr e; emit ", "
      emitParam ⟨d.textTy, false⟩ (d.textVal path)
      emit ")"
  | @Expr.jsonQuery _ _ _ _ _ e path _ => do
    if d.name == "SQLite" then
      emit "json_extract("; renderExpr e; emit ", "
      emitParam ⟨d.textTy, false⟩ (d.textVal path)
      emit ")"
    else
      emit "JSON_QUERY("; renderExpr e; emit ", "
      emitParam ⟨d.textTy, false⟩ (d.textVal path)
      emit ")"
  | @Expr.jsonExists _ _ _ _ _ e path _ => do
    if d.name == "SQLite" then
      emit "(json_type("; renderExpr e; emit ", "
      emitParam ⟨d.textTy, false⟩ (d.textVal path)
      emit ") IS NOT NULL)"
    else
      emit "JSON_EXISTS("; renderExpr e; emit ", "
      emitParam ⟨d.textTy, false⟩ (d.textVal path)
      emit ")"

def renderExprList {d : Dialect} {scope : Scope d} {ct : ColTy d} :
    ExprList d scope ct → Bool → SqlM d Unit
  | .nil, _ => pure ()
  | .cons e rest, true => do
    renderExpr e
    renderExprList rest false
  | .cons e rest, false => do
    emit ", "
    renderExpr e
    renderExprList rest false

def renderCaseBranches {d : Dialect} {scope : Scope d} {ct : ColTy d} :
    CaseBranches d scope ct → SqlM d Unit
  | .nil => pure ()
  | .cons cond val rest => do
    emit " WHEN "; renderExpr cond; emit " THEN "; renderExpr val
    renderCaseBranches rest

end

/-! ### FROM, ORDER BY, Pagination -/

def renderFrom {d : Dialect} {scope : Scope d} : From d scope → SqlM d Unit
  | .base t alias =>
    if alias == t.name then
      emit (d.quoteIdent t.name)
    else
      emit s!"{d.quoteIdent t.name} AS {d.quoteIdent alias}"
  | .join kind lhs rhs onCond _ _ => do
    renderFrom lhs
    emit s!" {kind.toSql} "
    renderFrom rhs
    emit " ON "
    renderExpr onCond

def renderOrderItem {d : Dialect} {scope : Scope d} (o : OrderItem d scope) : SqlM d Unit := do
  renderExpr o.expr
  match o.dir with
  | .asc  => emit " ASC"
  | .desc => emit " DESC"
  match o.nulls with
  | .default    => pure ()
  | .nullsFirst => emit " NULLS FIRST"
  | .nullsLast  => emit " NULLS LAST"

def renderOrderBy {d : Dialect} {scope : Scope d} (items : List (OrderItem d scope)) : SqlM d Unit := do
  if !items.isEmpty then
    emit " ORDER BY "
    emitSep ", " items renderOrderItem

def renderPagination {d : Dialect} (limit offset : Option Nat) : SqlM d Unit := do
  if d.supports .limitClause then
    match limit with
    | some n => emit s!" LIMIT {n}"
    | none   => pure ()
    match offset with
    | some m => emit s!" OFFSET {m}"
    | none   => pure ()
  else
    match offset with
    | some m => emit s!" OFFSET {m} ROWS"
    | none   => pure ()
    match limit with
    | some n => emit s!" FETCH FIRST {n} ROWS ONLY"
    | none   => pure ()

/-! ### Aggregate & Window Rendering -/

def renderAggExpr {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)} {ct : ColTy d} :
    AggExpr d scope keys ct → SqlM d Unit
  | .key r _ => emit r.renderSql
  | .countAll => emit "COUNT(*)"
  | .count e => do emit "COUNT("; renderExpr e; emit ")"
  | @AggExpr.sum _ _ _ _ _ _ e => do emit "SUM("; renderExpr e; emit ")"
  | @AggExpr.avg _ _ _ _ _ _ e => do emit "AVG("; renderExpr e; emit ")"
  | @AggExpr.min _ _ _ _ _ _ e => do emit "MIN("; renderExpr e; emit ")"
  | @AggExpr.max _ _ _ _ _ _ e => do emit "MAX("; renderExpr e; emit ")"
  | .anyValue _ e => do emit "ANY_VALUE("; renderExpr e; emit ")"
  | .lit ct v => emitParam ct v
  | @AggExpr.eq _ _ _ _ _ _ _ a b => do emit "("; renderAggExpr a; emit " = "; renderAggExpr b; emit ")"
  | @AggExpr.gt _ _ _ _ _ _ _ a b => do emit "("; renderAggExpr a; emit " > "; renderAggExpr b; emit ")"
  | @AggExpr.ge _ _ _ _ _ _ _ a b => do emit "("; renderAggExpr a; emit " >= "; renderAggExpr b; emit ")"
  | @AggExpr.lt _ _ _ _ _ _ _ a b => do emit "("; renderAggExpr a; emit " < "; renderAggExpr b; emit ")"
  | @AggExpr.le _ _ _ _ _ _ _ a b => do emit "("; renderAggExpr a; emit " <= "; renderAggExpr b; emit ")"
  | .and a b => do emit "("; renderAggExpr a; emit " AND "; renderAggExpr b; emit ")"
  | .or a b => do emit "("; renderAggExpr a; emit " OR "; renderAggExpr b; emit ")"
  | .isNotNull a => do emit "("; renderAggExpr a; emit " IS NOT NULL)"
  | .coalesce a b => do emit "COALESCE("; renderAggExpr a; emit ", "; renderAggExpr b; emit ")"

def renderWindowSpec {d : Dialect} {scope : Scope d} (spec : WindowSpec d scope) : SqlM d Unit := do
  emit " OVER ("
  let hasPart := !spec.partitionBy.isEmpty
  if hasPart then
    emit "PARTITION BY "
    emitSep ", " spec.partitionBy fun r => emit r.renderSql
  if !spec.orderBy.isEmpty then
    if hasPart then emit " "
    emit "ORDER BY "
    emitSep ", " spec.orderBy renderOrderItem
  emit ")"

def renderWindowExpr {d : Dialect} {scope : Scope d} {ct : ColTy d} :
    WindowExpr d scope ct → SqlM d Unit
  | .rowNumber _ spec => do emit "ROW_NUMBER()"; renderWindowSpec spec
  | .rank _ spec => do emit "RANK()"; renderWindowSpec spec
  | .denseRank _ spec => do emit "DENSE_RANK()"; renderWindowSpec spec
  | @WindowExpr.sumOver _ _ _ _ _ _ e spec => do emit "SUM("; renderExpr e; emit ")"; renderWindowSpec spec
  | .countOver _ e spec => do emit "COUNT("; renderExpr e; emit ")"; renderWindowSpec spec

def renderSelectItem {d : Dialect} {scope : Scope d} (item : SelectItem d scope) : SqlM d Unit := do
  match item.item with
  | .expr e   => renderExpr e
  | .window w => renderWindowExpr w
  match item.alias with
  | some a => emit s!" AS {d.quoteIdent a}"
  | none   => pure ()

/-! ### Top-Level Query & DML Renderers -/

def renderQueryM {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols) : SqlM d Unit := do
  emit (if q.isDistinct then "SELECT DISTINCT " else "SELECT ")
  emitSep ", " cols fun r => emit r.renderSql
  emit " FROM "
  renderFrom q.fromTree
  match q.whereClause with
  | some w => do emit " WHERE "; renderExpr w
  | none   => pure ()
  renderOrderBy q.orderByClause
  renderPagination q.limitClause q.offsetClause

def toSql {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols) : RenderedSql d :=
  runRender (renderQueryM q)

def exprQueryToSql {d : Dialect} {scope : Scope d} {items : List (SelectItem d scope)}
    (q : ExprQuery d scope items) : RenderedSql d :=
  runRender do
    emit (if q.isDistinct then "SELECT DISTINCT " else "SELECT ")
    emitSep ", " items renderSelectItem
    emit " FROM "
    renderFrom q.fromTree
    match q.whereClause with
    | some w => do emit " WHERE "; renderExpr w
    | none   => pure ()
    renderOrderBy q.orderByClause
    renderPagination q.limitClause q.offsetClause

def groupedToSql {d : Dialect} {scope : Scope d}
    {keys : List (ColRef scope)} {items : List (AggItem d scope keys)}
    (q : GroupedQuery d scope keys items) : RenderedSql d :=
  runRender do
    emit "SELECT "
    emitSep ", " items fun it => do
      renderAggExpr it.expr
      match it.alias with
      | some a => emit s!" AS {d.quoteIdent a}"
      | none   => pure ()
    emit " FROM "
    renderFrom q.fromTree
    match q.whereClause with
    | some w => do emit " WHERE "; renderExpr w
    | none   => pure ()
    emit " GROUP BY "
    emitSep ", " keys fun r => emit r.renderSql
    match q.havingClause with
    | some h => do emit " HAVING "; renderAggExpr h
    | none   => pure ()
    renderOrderBy q.orderByClause
    renderPagination q.limitClause q.offsetClause

def setOpToSql {d : Dialect}
    {s1 s2 : Scope d} {c1 : List (ColRef s1)} {c2 : List (ColRef s2)}
    (q : SetOpQuery d (s1 := s1) (s2 := s2) (c1 := c1) (c2 := c2)) : RenderedSql d :=
  runRender do
    renderQueryM q.lhs
    emit s!" {q.op.toSql} "
    renderQueryM q.rhs

def withToSql {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : WithQuery d scope cols) : RenderedSql d :=
  runRender do
    if !q.ctes.isEmpty then
      let anyRec := q.ctes.any (·.recursive)
      emit (if anyRec then "WITH RECURSIVE " else "WITH ")
      emitSep ", " q.ctes fun cte => do
        emit s!"{d.quoteIdent cte.name} AS ({cte.sqlBody})"
        for w in cte.params do
          emitWire w
      emit " "
    renderQueryM q.body

def insertToSql {d : Dialect} {t : Table d} {ret : List t.Col}
    (q : InsertQuery d t ret) : RenderedSql d :=
  runRender do
    emit s!"INSERT INTO {d.quoteIdent t.name} ("
    emitSep ", " q.assignments fun a => emit (d.quoteIdent (t.colSql a.col))
    emit ") VALUES ("
    emitSep ", " q.assignments fun a => emitParam (t.colTy a.col) a.val
    emit ")"
    if !ret.isEmpty then
      emit " RETURNING "
      emitSep ", " ret fun c => emit (d.quoteIdent (t.colSql c))

def updateToSql {d : Dialect} {t : Table d} {ret : List t.Col}
    (q : UpdateQuery d t ret) : RenderedSql d :=
  runRender do
    emit s!"UPDATE {d.quoteIdent t.name} SET "
    emitSep ", " q.assignments fun a => do
      emit s!"{d.quoteIdent (t.colSql a.col)} = "
      emitParam (t.colTy a.col) a.val
    match q.whereClause with
    | some w => do emit " WHERE "; renderExpr w
    | none   => pure ()
    if !ret.isEmpty then
      emit " RETURNING "
      emitSep ", " ret fun c => emit (d.quoteIdent (t.colSql c))

def deleteToSql {d : Dialect} {t : Table d} {ret : List t.Col}
    (q : DeleteQuery d t ret) : RenderedSql d :=
  runRender do
    emit s!"DELETE FROM {d.quoteIdent t.name}"
    match q.whereClause with
    | some w => do emit " WHERE "; renderExpr w
    | none   => pure ()
    if !ret.isEmpty then
      emit " RETURNING "
      emitSep ", " ret fun c => emit (d.quoteIdent (t.colSql c))

end Codd.Sql
