module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.NumberTheory.KFull
open Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[powerfulPart_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma main
  {n p : ℕ} :
-- imply
  (powerfulPart n).factorization p =
    if 2 ≤ n.factorization p then n.factorization p else 0 := by
-- proof
  unfold powerfulPart
  rw [Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)).ne_zero)]
  have hterm : ∀ q : ℕ, q ∈ n.primeFactors.filter (fun q => 2 ≤ n.factorization q) →
      (q ^ n.factorization q).factorization p =
        if q = p then n.factorization q else 0 := by
    intro q hq
    have hqprime : q.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)
    by_cases hqp : q = p
    · subst hqp
      rw [ite_eq_left rfl, Nat.factorization_pow_self hqprime]
    · rw [ite_eq_right hqp, Nat.factorization_pow, Finsupp.smul_apply,
        hqprime.factorization, Finsupp.single_apply, ite_eq_right hqp,
        smul_eq_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hp2 : 2 ≤ n.factorization p
  · rw [ite_eq_left hp2]
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hp2
    have hprime : p.Prime := by
      by_contra hnp
      have h0 := Nat.factorization_eq_zero_of_not_prime n hnp
      omega
    have hdvd : p ∣ n := by
      by_contra hnd
      have h0 := Nat.factorization_eq_zero_of_not_dvd hnd
      omega
    have hpmem : p ∈ n.primeFactors.filter (fun q => 2 ≤ n.factorization q) := by
      rw [Finset.mem_filter]
      exact ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdvd, hn0⟩, hp2⟩
    rw [ite_eq_left hpmem]
  · rw [ite_eq_right hp2]
    have hnotmem : p ∉ n.primeFactors.filter (fun q => 2 ≤ n.factorization q) :=
      fun h => hp2 (Finset.mem_filter.mp h).2
    rw [ite_eq_right hnotmem]


/--
[powerfulPart_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev Nat.powerfulPart_factorization := @_root_.main


/--
[powerfulPart_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma powerfulPart_dvd_path
  {n : ℕ} :
-- imply
  powerfulPart n ∣ n := by
-- proof
  rcases eq_or_ne n 0 with rfl | hn
  · rw [powerfulPart_zero]
    exact one_dvd 0
  · have hpos : powerfulPart n ≠ 0 := by
      unfold powerfulPart
      exact Finset.prod_ne_zero_iff.mpr fun q hq =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors
          (Finset.mem_of_mem_filter q hq)).ne_zero
    rw [← Nat.factorization_le_iff_dvd hpos hn]
    intro q
    rw [main]
    split_ifs with h
    · exact le_rfl
    · exact zero_le _


/--
[powerfulPart_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev Nat.powerfulPart_dvd := @_root_.powerfulPart_dvd_path


/--
[isKFull_iff_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma isKFull_iff_factorization_path
  {k n : ℕ}
-- given
  (hn : n ≠ 0) :
-- imply
  IsKFull k n ↔ ∀ p : ℕ, p.Prime → p ∣ n → k ≤ n.factorization p := by
-- proof
  constructor
  · intro h p hp hpn
    exact (hp.pow_dvd_iff_le_factorization hn).mp (h.2 p hp hpn)
  · intro h
    exact ⟨hn, fun p hp hpn => (hp.pow_dvd_iff_le_factorization hn).mpr (h p hp hpn)⟩


/--
[isKFull_iff_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev Nat.isKFull_iff_factorization := @_root_.isKFull_iff_factorization_path


/--
[not_isKFull_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma not_isKFull_zero_path
  {k : ℕ} :
-- imply
  ¬ IsKFull k 0 :=
-- proof
  fun h => h.1 rfl


/--
[not_isKFull_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev Nat.not_isKFull_zero := @_root_.not_isKFull_zero_path


/--
[isKFull_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma isKFull_one_path
  {k : ℕ} :
-- imply
  IsKFull k 1 :=
-- proof
  ⟨one_ne_zero, fun _p hp hpn => absurd (Nat.dvd_one.mp hpn) hp.ne_one⟩


/--
[isKFull_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev Nat.isKFull_one := @_root_.isKFull_one_path


/--
[isKFull_k_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma isKFull_k_eq_zero_path
  {n : ℕ} :
-- imply
  IsKFull 0 n ↔ n ≠ 0 := by
-- proof
  constructor
  · exact fun h => h.1
  · intro hn
    refine ⟨hn, fun p _ _ => ?_⟩
    rw [pow_zero]
    exact one_dvd n


/--
[isKFull_k_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev Nat.isKFull_k_eq_zero := @_root_.isKFull_k_eq_zero_path


/--
[isKFull_k_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma isKFull_k_eq_one_path
  {n : ℕ} :
-- imply
  IsKFull 1 n ↔ n ≠ 0 := by
-- proof
  constructor
  · exact fun h => h.1
  · intro hn
    exact ⟨hn, fun _ _ hpn => by simpa using hpn⟩


/--
[isKFull_k_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev Nat.isKFull_k_eq_one := @_root_.isKFull_k_eq_one_path


/--
[isKFull_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma isKFull_mono_path
  {j k n : ℕ}
-- given
  (hjk : j ≤ k)
  (h : IsKFull k n) :
-- imply
  IsKFull j n :=
-- proof
  ⟨h.1, fun p hp hpn => (pow_dvd_pow p hjk).trans (h.2 p hp hpn)⟩


/--
[isKFull_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev Nat.isKFull_mono := @_root_.isKFull_mono_path


/--
[isKFull_of_two_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma isKFull_of_two_le_path
  {k n : ℕ}
-- given
  (hk : 2 ≤ k)
  (h : IsKFull k n) :
-- imply
  IsKFull 2 n :=
-- proof
  isKFull_mono_path hk h


/--
[isKFull_of_two_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev Nat.isKFull_of_two_le := @_root_.isKFull_of_two_le_path


/--
[isKFull_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma isKFull_two_path
  {n : ℕ} :
-- imply
  IsKFull 2 n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n :=
-- proof
  Iff.rfl


/--
[isKFull_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev Nat.isKFull_two := @_root_.isKFull_two_path


/--
[powerfulPart_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma powerfulPart_zero_eq_path
  :
-- imply
  powerfulPart 0 = 1 := by
-- proof
  apply Nat.powerfulPart_zero


/--
[powerfulPart_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
public abbrev powerfulPart_zero_eq := @_root_.powerfulPart_zero_eq_path

/--
[powerfulPart_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/KFull.lean)
-/
@[path]
private lemma powerfulPart_one_eq_path
  :
-- imply
  powerfulPart 1 = 1 := by
-- proof
  apply Nat.powerfulPart_one


-- created on 2026-10-20
-- updated on 2026-12-30