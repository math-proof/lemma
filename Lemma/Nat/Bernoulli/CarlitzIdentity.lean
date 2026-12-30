module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.Bernoulli.CarlitzIdentity
open Nat Finset
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[S_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
@[path]
private lemma main (m n : ℕ) : S (m + 1) n = S m n + S m (n + 1) := by
  simp only [S]
  rw [sum_range_succ']
  simp only [choose_zero_right, Nat.cast_one, one_mul, add_zero]
  simp_rw [choose_succ_succ, Nat.cast_add, add_mul]
  rw [sum_add_distrib]
  have hfirst :
    (∑ x ∈ range (m + 1), (m.choose x : ℚ) * bernoulli (n + (x + 1))) =
      ∑ x ∈ range (m + 1), (m.choose x : ℚ) * bernoulli (n + 1 + x) := by
    apply sum_congr rfl
    intro x hx
    rw [Nat.add_comm x 1, ← Nat.add_assoc]
  have hshift :
    (∑ x ∈ range (m + 1), (m.choose x.succ : ℚ) * bernoulli (n + (x + 1))) +
      bernoulli n =
      ∑ x ∈ range (m + 1), (m.choose x : ℚ) * bernoulli (n + x) := by
    rw [sum_range_succ, sum_range_succ']
    simp [add_comm, add_left_comm]
  rw [hfirst, ← hshift]
  ring


/--
[S_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
public abbrev MetaMathlibExt.S_succ := @_root_.main


/--
[A_zero_left](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
@[path]
private lemma A_zero_left_path (n : ℕ) : A 0 n = bernoulli n := by
  simp [A, S]


/--
[A_zero_left](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
public abbrev MetaMathlibExt.A_zero_left := @_root_.A_zero_left_path


/--
[A_zero_right](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
@[path]
private lemma A_zero_right_path (n : ℕ) : A n 0 = bernoulli n := by
  rw [A]
  have h := Polynomial.bernoulli_eval_one n
  rw [Polynomial.bernoulli] at h
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one] at h
  rw [show S n 0 = bernoulli' n by simpa [S, mul_comm] using h]
  simp [bernoulli'_eq_bernoulli, ← mul_assoc, ← sq, ← pow_mul, mul_comm n 2]


/--
[A_zero_right](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
public abbrev MetaMathlibExt.A_zero_right := @_root_.A_zero_right_path


/--
[A_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
@[path]
private lemma A_succ_path (m n : ℕ) :
  A (m + 1) n = -A m n - A m (n + 1) := by
  simp only [A, main, pow_succ]
  ring


/--
[A_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
public abbrev MetaMathlibExt.A_succ := @_root_.A_succ_path


/--
[A_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
@[path]
private lemma A_symm_path (m n : ℕ) : A m n = A n m := by
  induction m generalizing n with
  | zero => rw [A_zero_left_path, A_zero_right_path]
  | succ m ih =>
    rw [A_succ_path, ih n, ih (n + 1), A_succ_path]
    ring


/--
[A_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
public abbrev MetaMathlibExt.A_symm := @_root_.A_symm_path


/--
[carlitz_bernoulli_sum_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/CarlitzIdentity.lean)
-/
@[path]
private lemma carlitz_bernoulli_sum_symm_path
  {m n : ℕ} :
-- imply
  (-1 : ℚ) ^ m * (Finset.range (m + 1)).sum
    (fun k => (Nat.choose m k : ℚ) * bernoulli (n + k)) =
    (-1 : ℚ) ^ n * (Finset.range (n + 1)).sum
    (fun k => (Nat.choose n k : ℚ) * bernoulli (m + k)) := by
-- proof
  exact A_symm_path m n


-- created on 2026-10-20
-- updated on 2026-12-30