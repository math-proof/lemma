import Mathlib
import Initialize.Tactic.Attr.Basic
import Abbrev.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part5
import Lemma.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctor
open CategoryTheory Category MonoidalCategory


/--
[Proposition_1_34_7](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_34_7.lean)
-/
@[path]
private lemma main
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {F₁ F₂ : TensorCategories.QuasiFiberFunctor k C}
-- given
  (h : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)) :
-- imply
  Nonempty (F₁.F ≅ F₂.F) := by
-- proof
  -- out of reach: uniqueness of quasi-fibre functors (EGNO Prop. 1.34.7) has no proof here; the `Theorem/` twin only calls the nonexistent `TensorCategories.prop_1_34_7`
  revert h
  sorry


-- created on 2026-10-23
-- updated on 2027-01-01
