module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[Ioc_zero_one_uncountable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/RealNumbers/Uncountability.lean)
-/
@[path]
private lemma main :
-- imply
  ¬ Set.Countable (Set.Ioc (0:ℝ) 1) := by
-- proof
  rw [← Cardinal.le_aleph0_iff_set_countable, not_le,
    Cardinal.mk_Ioc_real (by norm_num : (0:ℝ) < 1)]
  apply Cardinal.aleph0_lt_continuum


/--
[Ioc_zero_one_uncountable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/RealNumbers/Uncountability.lean)
-/
public abbrev RealNumbers.Ioc_zero_one_uncountable := @_root_.main



/--
[real_uncountable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/RealNumbers/Uncountability.lean)
-/
@[path]
private lemma real_uncountable_path :
-- imply
  ¬ Set.Countable (Set.univ : Set ℝ) :=
-- proof
  Cardinal.not_countable_real


-- created on 2026-10-23
-- updated on 2026-12-30