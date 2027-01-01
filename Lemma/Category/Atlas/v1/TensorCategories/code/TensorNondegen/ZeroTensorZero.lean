import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.TensorCategories.code.TensorNondegen.ZeroTensorZero
open CategoryTheory MonoidalCategory Category CategoryTheory.Limits ZeroObject TensorNondegen


/--
[isZero_of_tensorSelf_isZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/TensorNondegen/ZeroTensorZero.lean)
-/
@[path]
private lemma main
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {X : C}
-- given
  (h : IsZero (X ⊗ X)) :
-- imply
  IsZero X := by
-- proof
  -- false as stated: the proof needs `MonoidalPreadditive`/`RigidCategory`/`BraidedCategory` (counterexample: the ideal `(x)` in `k[x]/(x²)`-Mod)
  revert h
  sorry


-- created on 2026-10-23
-- updated on 2027-01-01
