module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.GeneralizedStirlingNumbers
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[generalizedStirlingFirst_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/GeneralizedStirlingNumbers.lean)
-/
@[path]
private lemma main
  {n m : ℕ}
  {x : ℝ}
-- given
  (h : m ≤ n) :
-- imply
  generalizedStirlingFirst n m x =
    Finset.sum (Finset.range (n - m + 1)) (fun i =>
    (Nat.choose (i + m) m : ℝ) * (Nat.stirlingFirst n (i + m) : ℝ) * x ^ i) :=
-- proof
  rfl


/--
[generalizedStirlingFirst_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/GeneralizedStirlingNumbers.lean)
-/
public abbrev MetaMathlibExt.generalizedStirlingFirst_eq_sum := @_root_.main


/--
[generalizedStirlingSecond_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/GeneralizedStirlingNumbers.lean)
-/
@[path]
private lemma generalizedStirlingSecond_eq_sum_path
  {n m : ℕ}
  {x : ℝ}
-- given
  (h : m ≤ n) :
-- imply
  generalizedStirlingSecond n m x =
    Finset.sum (Finset.range (n - m + 1)) (fun i =>
    (Nat.choose n i : ℝ) * (Nat.stirlingSecond (n - i) m : ℝ) * x ^ i) :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30