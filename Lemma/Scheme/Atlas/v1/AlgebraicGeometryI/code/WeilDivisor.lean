module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.WeilDivisor
open WeilDivisor
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isEffective_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/WeilDivisor.lean)
-/
@[path]
private lemma main
  {Y : Type*} :
-- imply
  IsEffective (0 : WeilDivisor.Group Y) := by
-- proof
  intro y; simp


/--
[isEffective_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/WeilDivisor.lean)
-/
public abbrev WeilDivisor.isEffective_zero := @_root_.main



/--
[isEffective_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/WeilDivisor.lean)
-/
@[path]
private lemma isEffective_add_path
  {D₁ D₂ : WeilDivisor.Group Y}
-- given
  (h₁ : IsEffective D₁)
  (h₂ : IsEffective D₂) :
-- imply
  IsEffective (D₁ + D₂) := by
-- proof
  intro y
  simp [Finsupp.add_apply]
  exact add_nonneg (h₁ y) (h₂ y)


-- created on 2026-10-23
-- updated on 2026-12-30