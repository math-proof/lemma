module

public import Mathlib
public import Structure.v1.Atlas.TensorCategories.code.TannakaReconstruction
open CategoryTheory

public section

/--
[endForget](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/TannakaReconstruction.lean)
-/
public theorem endForget_eq
  {k : Type u}
  [CommRing k]
  {A : Type u}
  [Ring A]
  [Algebra k A]
  {r : k}
  {x : EndForget₂ A} :
-- imply
  endForget₂AlgebraMap k A r * x = x * endForget₂AlgebraMap k A r := by
-- proof
  exact endForget₂_algebraMap_comm k A r x
public abbrev _root_.Category.Atlas.v1.TensorCategories.code.TannakaReconstruction.endforget_eq
  {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
  (r : k) (x : EndForget₂ A) :
  endForget₂AlgebraMap k A r * x = x * endForget₂AlgebraMap k A r :=
  endForget_eq (k := k) (A := A) (r := r) (x := x)



-- created on 2026-10-23
