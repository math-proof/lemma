module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.SylvesterSchur.PrimeCounting
public import Lemma.Nat.SylvesterSchur.ChooseFactorization
open scoped BigOperators
open Finset Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[pow_mul_descFactorial_le_pow_mul_descFactorial](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ErdosLayers.lean)
`N * (M - i) ≤ M * (N - i)` whenever `i ≤ M ≤ N`; multiplying over `i < r`
gives the comparison used to lift lower bounds from `Nat.choose M r` to
`Nat.choose N r`. -/
@[path]
private lemma main {M N r : ℕ}
  (hrM : r ≤ M) (hMN : M ≤ N) :
  N ^ r * M.descFactorial r ≤ M ^ r * N.descFactorial r := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  calc
    N ^ r * ∏ i ∈ Finset.range r, (M - i)
        = (∏ _i ∈ Finset.range r, N) * ∏ i ∈ Finset.range r, (M - i) := by
          simp
    _ = ∏ i ∈ Finset.range r, (N * (M - i)) := by
          rw [Finset.prod_mul_distrib]
    _ ≤ ∏ i ∈ Finset.range r, (M * (N - i)) := by
          apply Finset.prod_le_prod
          intro i hi
          have hir : i < r := Finset.mem_range.mp hi
          have hiM : i ≤ M := by omega
          let d := N - M
          have hN : N = M + d := by
            dsimp [d]
            omega
          have hNsub : N - i = (M - i) + d := by
            dsimp [d]
            omega
          rw [hNsub, hN]
          have hsub : M - i ≤ M := Nat.sub_le M i
          nlinarith
    _ = (∏ _i ∈ Finset.range r, M) * ∏ i ∈ Finset.range r, (N - i) := by
          rw [Finset.prod_mul_distrib]
    _ = M ^ r * ∏ i ∈ Finset.range r, (N - i) := by
          simp


public abbrev Nat.SylvesterSchur.pow_mul_descFactorial_le_pow_mul_descFactorial := @_root_.main


/--
[pow_mul_choose_le_pow_mul_choose](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ErdosLayers.lean)
-/
@[path]
private lemma pow_mul_choose_le_pow_mul_choose_path
  {M N r : ℕ}
-- given
  (hrM : r ≤ M)
  (hMN : M ≤ N) :
-- imply
  N ^ r * Nat.choose M r ≤ M ^ r * Nat.choose N r := by
-- proof
  have hdesc :=
    main (M := M) (N := N) (r := r)
      hrM hMN
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hmul :
      r ! * (N ^ r * Nat.choose M r) ≤ r ! * (M ^ r * Nat.choose N r) := by
    calc
      r ! * (N ^ r * Nat.choose M r) = N ^ r * (r ! * Nat.choose M r) := by
        ring
      _ ≤ M ^ r * (r ! * Nat.choose N r) := hdesc
      _ = r ! * (M ^ r * Nat.choose N r) := by
        ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos r)

/- Contrapositive of the `N / 3` first-layer Erdős bound. -/


/--
[pow_mul_choose_le_pow_mul_choose](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ErdosLayers.lean)
-/
public abbrev Nat.SylvesterSchur.pow_mul_choose_le_pow_mul_choose := @_root_.pow_mul_choose_le_pow_mul_choose_path


/--
[exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_choose](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ErdosLayers.lean)
-/
@[path]
private lemma exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_choose_path {N r : ℕ}
  (hN : 0 < N) (hrN : r ≤ N) (h2rN : 2 * r ≤ N) (hN6 : 6 ≤ N)
  (hbound :
    (∏ j ∈ Finset.range (Nat.log 2 N),
      if j = 0 then primorial (N / 3) else primorial (Nat.nthRoot (j + 1) N)) <
      Nat.choose N r) :
  ∃ p : ℕ, p.Prime ∧ r < p ∧ p ∣ Nat.choose N r := by
  apply exists_large_prime_dvd_choose_of_not_forall_prime_dvd_le
  intro hsmall
  exact (not_lt_of_ge
    (choose_le_prod_erdos_div_three_layers_of_no_large hN hrN h2rN hN6 hsmall))
    hbound

/- Rational lower-bound formulation using the `N / 3` first-layer Erdős bound. -/


/--
[exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_choose](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ErdosLayers.lean)
-/
public abbrev Nat.SylvesterSchur.exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_choose := @_root_.exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_choose_path


/--
[exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ErdosLayers.lean)
-/
@[path]
private lemma exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_lower_bound_path
  {N r : ℕ} (hN : 0 < N) (hrN : r ≤ N) (h2rN : 2 * r ≤ N) (hN6 : 6 ≤ N)
  (hbound :
    (((∏ j ∈ Finset.range (Nat.log 2 N),
      if j = 0 then primorial (N / 3) else primorial (Nat.nthRoot (j + 1) N) : ℕ) :
      ℚ) <
      ((N + 1 - r : ℕ) ^ r : ℚ) / (r ! : ℚ))) :
  ∃ p : ℕ, p.Prime ∧ r < p ∧ p ∣ Nat.choose N r := by
  exact exists_large_prime_dvd_choose_of_upper_lt_lower
    (fun hsmall => choose_le_prod_erdos_div_three_layers_of_no_large hN hrN h2rN hN6 hsmall)
    hbound


/--
[exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ErdosLayers.lean)
-/
public abbrev Nat.SylvesterSchur.exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_lower_bound := @_root_.exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_lower_bound_path


/--
[exists_large_prime_dvd_choose_of_factorial_mul_prod_erdos_div_three_layers_lt_lower_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ErdosLayers.lean)
-/
@[path]
private lemma exists_large_prime_dvd_choose_of_factorial_mul_prod_erdos_div_three_layers_lt_lower_pow_path
  {N r : ℕ}
-- given
  (hN : 0 < N)
  (hrN : r ≤ N)
  (h2rN : 2 * r ≤ N)
  (hN6 : 6 ≤ N)
  (hbound : r ! * (∏ j ∈ Finset.range (Nat.log 2 N), if j = 0 then primorial (N / 3) else primorial (Nat.nthRoot (j + 1) N)) < (N + 1 - r) ^ r) :
-- imply
  ∃ p : ℕ, p.Prime ∧ r < p ∧ p ∣ Nat.choose N r := by
-- proof
  apply exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_lower_bound_path
    hN hrN h2rN hN6
  rw [lt_div_iff₀' (by exact_mod_cast Nat.factorial_pos r)]
  norm_cast


/--
[exists_large_prime_dvd_choose_of_factorial_mul_prod_erdos_div_three_layers_lt_lower_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ErdosLayers.lean)
-/
public abbrev Nat.SylvesterSchur.exists_large_prime_dvd_choose_of_factorial_mul_prod_erdos_div_three_layers_lt_lower_pow := @_root_.exists_large_prime_dvd_choose_of_factorial_mul_prod_erdos_div_three_layers_lt_lower_pow_path


/--
[exists_large_prime_dvd_choose_of_mul_prod_erdos_div_three_layers_lt_four_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ErdosLayers.lean)
-/
@[path]
private lemma exists_large_prime_dvd_choose_of_mul_prod_erdos_div_three_layers_lt_four_pow_path
  {N r : ℕ}
-- given
  (hr : 4 ≤ r)
  (h2rN : 2 * r ≤ N)
  (hN6 : 6 ≤ N)
  (hbound : r * (∏ j ∈ Finset.range (Nat.log 2 N), if j = 0 then primorial (N / 3) else primorial (Nat.nthRoot (j + 1) N)) < 4 ^ r) :
-- imply
  ∃ p : ℕ, p.Prime ∧ r < p ∧ p ∣ Nat.choose N r := by
-- proof
  apply exists_large_prime_dvd_choose_of_prod_erdos_div_three_layers_lt_choose_path
  · omega
  · omega
  · exact h2rN
  · exact hN6
  have hcentral_le : Nat.centralBinom r ≤ Nat.choose N r := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_le_choose r h2rN
  have hlower : 4 ^ r < r * Nat.choose N r := by
    exact (Nat.four_pow_lt_mul_centralBinom r hr).trans_le
      (Nat.mul_le_mul_left r hcentral_le)
  by_contra hnot
  push Not at hnot
  have hmul :
      r * Nat.choose N r ≤
        r * (∏ j ∈ Finset.range (Nat.log 2 N),
          if j = 0 then primorial (N / 3) else primorial (Nat.nthRoot (j + 1) N)) :=
    Nat.mul_le_mul_left r hnot
  exact (not_lt_of_ge hbound.le) (hlower.trans_le hmul)


-- created on 2026-10-20
-- updated on 2026-12-30