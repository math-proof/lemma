module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.NumberTheory.Padics.Digits.Part2
open PadicInt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[padicDigit_mul_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
@[path]
private lemma main
  {p : Nat} [hp : Fact p.Prime]
  (a : ℤ_[p])
  (n : Nat) :
-- imply
  padicDigit a n * p ^ n = a.appr (n + 1) - a.appr n := by
-- proof
  unfold padicDigit
  exact Nat.div_mul_cancel (dvd_appr_sub_appr a n (n + 1) (Nat.le_succ n))


/--
[padicDigit_mul_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
public abbrev PadicInt.padicDigit_mul_pow := @_root_.main


/--
[appr_succ_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
@[path]
private lemma appr_succ_eq_path
  {p : Nat} [hp : Fact p.Prime]
  (a : ℤ_[p])
  (n : Nat) :
-- imply
  a.appr (n + 1) = a.appr n + padicDigit a n * p ^ n := by
-- proof
  have hle : a.appr n ≤ a.appr (n + 1) := appr_mono a (Nat.le_succ n)
  have h := main a n
  omega


/--
[appr_succ_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
public abbrev PadicInt.appr_succ_eq := @_root_.appr_succ_eq_path


/--
[appr_succ_eq_val](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
@[path]
private lemma appr_succ_eq_val_path
  {p : Nat} [hp : Fact p.Prime]
  {a : ℤ_[p]}
  {n : Nat} :
-- imply
  a.appr (n + 1) = a.appr n + (padicExpansion a n).val * p ^ n := by
-- proof
  simpa using appr_succ_eq_path a n


/--
[appr_succ_eq_val](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
public abbrev PadicInt.appr_succ_eq_val := @_root_.appr_succ_eq_val_path


/--
[appr_eq_sum_padicDigit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
@[path]
private lemma appr_eq_sum_padicDigit_path
  {p : Nat} [hp : Fact p.Prime]
  (a : ℤ_[p])
  (n : Nat) :
-- imply
  a.appr n = ∑ k ∈ Finset.range n, padicDigit a k * p ^ k := by
-- proof
  induction n with
  | zero => simp [appr]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, appr_succ_eq_path]


/--
[appr_eq_sum_padicDigit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
public abbrev PadicInt.appr_eq_sum_padicDigit := @_root_.appr_eq_sum_padicDigit_path


/--
[appr_eq_sum_expansion_val](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
@[path]
private lemma appr_eq_sum_expansion_val_path
  {p : Nat} [hp : Fact p.Prime]
  {a : ℤ_[p]}
  {n : Nat} :
-- imply
  a.appr n = ∑ k ∈ Finset.range n, (padicExpansion a k).val * p ^ k := by
-- proof
  simpa using appr_eq_sum_padicDigit_path a n


/--
[appr_eq_sum_expansion_val](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
public abbrev PadicInt.appr_eq_sum_expansion_val := @_root_.appr_eq_sum_expansion_val_path


/--
[padicDigit_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
@[path]
private lemma padicDigit_lt_eq_path
  {p : Nat} [hp : Fact p.Prime]
  {a : ℤ_[p]}
  {n : Nat} :
-- imply
  padicDigit a n < p := by
-- proof
  apply PadicInt.padicDigit_lt a n


/--
[padicDigit_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
public abbrev padicDigit_lt_eq := @_root_.padicDigit_lt_eq_path

/--
[padicExpansion_val](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/Digits.lean)
-/
@[path]
private lemma padicExpansion_val_eq_path
  {p : Nat} [hp : Fact p.Prime]
  {a : ℤ_[p]}
  {n : Nat} :
-- imply
  (padicExpansion a n).val = padicDigit a n := by
-- proof
  apply PadicInt.padicExpansion_val a n


-- created on 2026-10-20
-- updated on 2026-12-30