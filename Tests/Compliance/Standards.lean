import Codd

namespace Tests.Compliance

open Codd.Core Codd.Dialect Codd.Sql Codd.Repo

def_table Items99 (dialect := Ansi99) (sql := "items") where
  id     : .int  @sql("id")     @pk @generated
  name   : .text @sql("name")
  amount : .int  @sql("amount")

def_table Items2003 (dialect := Ansi2003) (sql := "items") where
  id     : .int  @sql("id")     @pk @generated
  dept   : .text @sql("dept")
  amount : .int  @sql("amount")

def_table Events2016 (dialect := Ansi2016) (sql := "events") where
  id      : .int  @sql("id")      @pk @generated
  payload : .json @sql("payload")

def_table Items2023 (dialect := Ansi2023) (sql := "items") where
  id     : .int  @sql("id")     @pk @generated
  dept   : .text @sql("dept")
  note   : .text @sql("note")

private def assertEq (label expected actual : String) : IO Unit := do
  if expected != actual then
    throw <| IO.userError s!"[FAIL] {label}\n  expected: {expected}\n  actual:   {actual}"

def run : IO Unit := do
  -- SQL:1999: DISTINCT, CASE WHEN, IS DISTINCT FROM, UNION
  let caseE : Expr Ansi99 (Scope.single Items99) ⟨.text, false⟩ :=
    .caseWhen (ok := by codd_feature)
      (CaseBranches.ofList [(.gt (Items99.col .amount) (litInt 100), litText "high")])
      (litText "low")
  let q99 :=
    Items99.query
      |>.selectExprs [selectExpr (Items99.col .name), selectExpr caseE (alias := some "tier")]
      |>.where_ (fun i => isDistinctFrom (i .amount) 0)
  assertEq "SQL:1999 CASE + IS DISTINCT FROM"
    "SELECT \"name\", (CASE WHEN (\"amount\" > ?) THEN ? ELSE ? END) AS \"tier\" FROM \"items\" WHERE (\"amount\" IS DISTINCT FROM ?)"
    (exprQueryToSql q99).sql

  let u1 := from_ Items99 |>.selectCols [Items99.id, Items99.name]
  let u2 := from_ Items99 |>.selectCols [Items99.id, Items99.name]
  let unionQ := u1.union u2
  assertEq "SQL:1999 UNION"
    "SELECT \"id\", \"name\" FROM \"items\" UNION SELECT \"id\", \"name\" FROM \"items\""
    (setOpToSql unionQ).sql

  -- SQL:2003: Window functions (T611)
  let winQ :=
    from_ Items2003
      |>.selectExprs [
        selectExpr (col Items2003.dept),
        selectWin
          (.rowNumber (ok := by codd_feature)
            { partitionBy := [ColRef.ofSingle Items2003.dept]
              orderBy := [desc (col Items2003.amount)] })
          (alias := some "rn")
      ]
  assertEq "SQL:2003 Window ROW_NUMBER"
    "SELECT \"dept\", ROW_NUMBER() OVER (PARTITION BY \"dept\" ORDER BY \"amount\" DESC) AS \"rn\" FROM \"items\""
    (exprQueryToSql winQ).sql

  -- SQL:2008: OFFSET ... ROWS FETCH FIRST ... ROWS ONLY
  let pageQ := Items2003.query |>.selectCols [.id] |>.limit 10 |>.offset 20
  assertEq "SQL:2008 FETCH FIRST / OFFSET"
    "SELECT \"id\" FROM \"items\" OFFSET 20 ROWS FETCH FIRST 10 ROWS ONLY"
    (toSql pageQ).sql

  -- SQL:2016: SQL/JSON (T821 JSON_VALUE, T823 JSON_EXISTS)
  let jsonQ :=
    Events2016.query
      |>.selectExprs [
        selectExpr (.jsonValue (ok := by codd_feature) (Events2016.col .payload) "$.kind") (alias := some "kind")
      ]
      |>.where_ (fun e => .jsonExists (ok := by codd_feature) (e .payload) "$.user")
  assertEq "SQL:2016 JSON_VALUE + JSON_EXISTS"
    "SELECT JSON_VALUE(\"payload\", ?) AS \"kind\" FROM \"events\" WHERE JSON_EXISTS(\"payload\", ?)"
    (exprQueryToSql jsonQ).sql

  -- SQL:2023: ANY_VALUE aggregate (T626)
  let q2023 :=
    from_ Items2023
      |>.groupByCols [Items2023.dept]
      |>.select [
        aggKey (ColRef.ofSingle Items2023.dept),
        { ct := ⟨.text, false⟩, expr := .anyValue (ok := by codd_feature) (Items2023.col .note), alias := some "sample_note" }
      ]
  assertEq "SQL:2023 ANY_VALUE"
    "SELECT \"dept\", ANY_VALUE(\"note\") AS \"sample_note\" FROM \"items\" GROUP BY \"dept\""
    (groupedToSql q2023).sql

  IO.println "  [PASS] Compliance.Standards (6/6: SQL:1999, 2003, 2008, 2016 JSON, 2023)"

end Tests.Compliance
