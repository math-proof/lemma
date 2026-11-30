module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec21NormalExtension
open AlgebraicHartogs
public section


/--
[not_le_heightOnePrime_of_height_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec21NormalExtension.lean)
-/
@[path]
private lemma main
  [CommRing A]
  {I : Ideal A}
  {p : HeightOnePrime A}
-- given
  (hI : I.height ≥ 2) :
-- imply
  ¬(I ≤ p.asIdeal) := by
-- proof
  intro hle
  have h1 : I.height ≤ p.asIdeal.height := Ideal.height_mono hle
  rw [p.height_eq] at h1
  exact absurd (le_trans hI h1) (by norm_num)


-- created on 2026-10-23
-- updated on 2026-11-30
