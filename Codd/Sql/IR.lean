import Codd.Core

namespace Codd.Sql

open Codd.Core

/-- A single chunk in the driver-neutral SQL intermediate representation. -/
inductive SqlChunk (d : Dialect) where
  | raw   (text : String)
  | param (wire : d.Wire)

/-- Driver-neutral sequence of SQL text chunks and typed wire parameters. -/
structure SqlFragment (d : Dialect) where
  chunks : Array (SqlChunk d) := #[]

/-- Finalized SQL string with ordered bound parameters for execution. -/
structure RenderedSql (d : Dialect) where
  sql    : String
  params : Array d.Wire

instance {d : Dialect} : Repr (RenderedSql d) where
  reprPrec r _ := s!"RenderedSql(sql := {repr r.sql}, params := {repr r.params})"

namespace SqlFragment

/-- Render a `SqlFragment` using the dialect's placeholder convention (`$1` vs `?`). -/
def render {d : Dialect} (f : SqlFragment d) : RenderedSql d := Id.run do
  let mut out := ""
  let mut params : Array d.Wire := #[]
  for chunk in f.chunks do
    match chunk with
    | .raw s => out := out ++ s
    | .param w =>
      params := params.push w
      out := out ++ d.placeholder params.size
  pure { sql := out, params := params }

/-- Render a `SqlFragment` using driver-neutral `:p1, :p2, ...` placeholders. -/
def renderNeutral {d : Dialect} (f : SqlFragment d) : RenderedSql d := Id.run do
  let mut out := ""
  let mut params : Array d.Wire := #[]
  for chunk in f.chunks do
    match chunk with
    | .raw s => out := out ++ s
    | .param w =>
      params := params.push w
      out := out ++ s!":p{params.size}"
  pure { sql := out, params := params }

end SqlFragment

/-- Monad for building `SqlFragment d` without string-level placeholder bugs. -/
abbrev SqlM (d : Dialect) := StateM (Array (SqlChunk d))

namespace SqlM

def emit {d : Dialect} (s : String) : SqlM d Unit :=
  modify fun cs => cs.push (.raw s)

def emitParam {d : Dialect} (ct : ColTy d) (v : ct.toType) : SqlM d Unit :=
  modify fun cs => cs.push (.param (ct.encodeVal v))

def emitWire {d : Dialect} (w : d.Wire) : SqlM d Unit :=
  modify fun cs => cs.push (.param w)

def emitSep {d : Dialect} {α : Type _} (sep : String) (items : List α)
    (f : α → SqlM d Unit) : SqlM d Unit := do
  match items with
  | [] => pure ()
  | [x] => f x
  | x :: xs =>
    f x
    for y in xs do
      emit sep
      f y

def toFragment {d : Dialect} (m : SqlM d Unit) : SqlFragment d :=
  { chunks := (m.run #[]).2 }

def runRender {d : Dialect} (m : SqlM d Unit) : RenderedSql d :=
  (toFragment m).render

def runNeutral {d : Dialect} (m : SqlM d Unit) : RenderedSql d :=
  (toFragment m).renderNeutral

end SqlM

end Codd.Sql
