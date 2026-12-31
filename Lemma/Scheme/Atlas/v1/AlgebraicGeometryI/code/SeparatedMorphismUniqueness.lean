import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.v1.Atlas.AlgebraicGeometryI.code.SeparatedMorphismUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits


/--
[eq_of_agree_on_nonempty_open](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SeparatedMorphismUniqueness.lean)
-/
@[path]
private lemma eq_of_agree_on_nonempty_open
  {X Y : Scheme.{u}}
  [IrreducibleSpace X]
  [IsReduced X]
  [Y.IsSeparated]
  {f g : X ⟶ Y}
  {U : X.Opens}
-- given
  (hU_ne : (U : Set X).Nonempty)
  (h_agree : U.ι ≫ f = U.ι ≫ g) :
-- imply
  f = g := by
-- proof
  sorry
private lemma eq_of_agree_on_nonempty_open_over_base
  {X Y S : Scheme.{u}}
  [IrreducibleSpace X]
  [IsReduced X]
  {s : Y ⟶ S}
  [IsSeparated s]
  {g h : X ⟶ Y}
  {U : X.Opens}
-- given
  (hs : g ≫ s = h ≫ s)
  (hU_ne : (U : Set X).Nonempty)
  (h_agree : U.ι ≫ g = U.ι ≫ h) :
-- imply
  g = h := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
