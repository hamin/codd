import Codd.Core

namespace Codd.Codec

open Codd.Core

/--
Type-safe partial-update field for `UPDATE` statements:
- `keep`: do not include column in `SET`
- `set v`: update column to `v`
- `clear`: set column to `NULL` — **only constructible when `nullable = true`**!
-/
inductive PatchField (α : Type) : Bool → Type where
  | keep  : {nullable : Bool} → PatchField α nullable
  | set   : {nullable : Bool} → α → PatchField α nullable
  | clear : PatchField α true

namespace PatchField

def toVal? {d : Dialect} : (ct : ColTy d) →
    PatchField (d.toLean ct.base) ct.nullable → Option ct.toType
  | ⟨_, false⟩, .keep  => none
  | ⟨_, false⟩, .set v => some v
  | ⟨_, true⟩,  .keep  => none
  | ⟨_, true⟩,  .set v => some (some v)
  | ⟨_, true⟩,  .clear => some none

def toColAssign? {d : Dialect} {t : Table d} (c : t.Col)
    (p : PatchField (d.toLean (t.colTy c).base) (t.colTy c).nullable) :
    Option (ColAssign d t) :=
  (toVal? (t.colTy c) p).map fun v => { col := c, val := v }

end PatchField

end Codd.Codec
