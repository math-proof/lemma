module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
open Real
public section


/--
[corollary_1_45_16_fpdim_cosine](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Corollary_1_45_16.lean)
-/
@[path]
private lemma main
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {fpd : R.FPdimData}
  {i : ι}
-- given
  (hi : fpd.d i < 2) :
-- imply
  ∃ n : ℕ, n ≥ 3 ∧ fpd.d i = 2 * cos (pi / (n : ℝ)) :=
-- proof
  fpd.FPdim_lt_two_eq_cos i hi


-- created on 2026-10-23
-- updated on 2026-11-30
