module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.GroupTheory.BurnsidePaqb.CyclotomicField
open Polynomial
open BurnsidePaqb
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mem_cycSubfield_of_pow_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/CyclotomicField.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  {ζ : ℂ}
-- given
  (hm : m ≠ 0)
  (h : ζ ^ m = 1) :
-- imply
  ζ ∈ cycSubfield m := by
-- proof
  apply BurnsidePaqb.mem_cycSubfield_of_pow_eq_one m hm ζ h


/--
[mem_cycSubfield_of_pow_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/CyclotomicField.lean)
-/
public abbrev mem_cycSubfield_of_pow_eq_one_eq := @_root_.main

/--
[map_X_pow_sub_C_rat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/CyclotomicField.lean)
-/
@[path]
private lemma map_X_pow_sub_C_rat_eq_path
  {m : ℕ} :
-- imply
  ((X ^ m - C 1 : ℚ[X]).map (algebraMap ℚ ℂ)) = (X ^ m - C 1 : ℂ[X]) := by
-- proof
  apply BurnsidePaqb.map_X_pow_sub_C_rat m


/--
[map_X_pow_sub_C_rat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/CyclotomicField.lean)
-/
public abbrev map_X_pow_sub_C_rat_eq := @_root_.map_X_pow_sub_C_rat_eq_path

/--
[cyc_rootSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/CyclotomicField.lean)
-/
@[path]
private lemma cyc_rootSet_eq_path
  {m : ℕ}
-- given
  (hm : m ≠ 0) :
-- imply
  (X ^ m - C 1 : ℚ[X]).rootSet ℂ =
      ↑(Polynomial.nthRootsFinset m (1 : ℂ)) := by
-- proof
  apply BurnsidePaqb.cyc_rootSet m hm


/--
[cyc_rootSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/CyclotomicField.lean)
-/
public abbrev cyc_rootSet_eq := @_root_.cyc_rootSet_eq_path

/--
[cyc_isSplitting](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/CyclotomicField.lean)
-/
@[path]
private lemma cyc_isSplitting_eq_path
  {m : ℕ}
-- given
  (hm : m ≠ 0) :
-- imply
  (X ^ m - C 1 : ℚ[X]).IsSplittingField ℚ (cycSubfield m) := by
-- proof
  apply BurnsidePaqb.cyc_isSplitting m hm


/--
[cyc_isSplitting](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/CyclotomicField.lean)
-/
public abbrev cyc_isSplitting_eq := @_root_.cyc_isSplitting_eq_path

/--
[cycSubfield_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/CyclotomicField.lean)
-/
@[path]
private lemma cycSubfield_zero_eq_path
  :
-- imply
  cycSubfield 0 = ⊥ := by
-- proof
  apply BurnsidePaqb.cycSubfield_zero


-- created on 2026-10-20
-- updated on 2026-12-30