module
import all Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part44
import all Theorem.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part42
import all Abbrev.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part10
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.GroupTheory.Perm.Fin
public import Def.Combinatorics.Enumerative.Stirling.Part4
public import Lemma.Finset.Enumerative.Stirling
public import Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part44


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/ZagierCyclicPermutationProduct.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# Products of two cyclic permutations

This file proves Zagier's formula for the cycle-count distribution of the product of two
cyclic permutations. It also identifies unsigned Stirling numbers of the first kind with
permutations having a prescribed number of cycles, counting fixed points as cycles.
-/
namespace MetaMathlibExt

private theorem zagStirlingPolynomial_coeff (n k : ℕ) :
    (zagStirlingPolynomial n).coeff k = (Nat.stirlingFirst n k : ℤ) := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp [zagStirlingPolynomial]
      | succ k => simp [zagStirlingPolynomial, Polynomial.coeff_one]
  | succ n ih =>
      cases k with
      | zero =>
          rw [zagStirlingPolynomial, Finset.prod_range_succ]
          change ((zagStirlingPolynomial n) *
            (Polynomial.X + Polynomial.C (n : ℤ))).coeff 0 = _
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
            ← Polynomial.coeff_zero_eq_eval_zero, ih]
          cases n <;> simp
      | succ k =>
          rw [zagStirlingPolynomial, Finset.prod_range_succ]
          change ((zagStirlingPolynomial n) *
            (Polynomial.X + Polynomial.C (n : ℤ))).coeff (k + 1) = _
          rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X,
            Polynomial.coeff_mul_C, ih, ih, Nat.stirlingFirst_succ_succ]
          push_cast
          ring

private theorem zagStirlingPolynomial_natDegree_le (n : ℕ) :
    (zagStirlingPolynomial n).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [zagStirlingPolynomial_coeff, Nat.stirlingFirst_eq_zero_of_lt hk]
  exact Int.ofNat_zero

private theorem zagStirlingPolynomial_taylor_coeff (n k : ℕ) (a : ℤ) :
    (Polynomial.taylor a (zagStirlingPolynomial n)).coeff k =
      ∑ m ∈ Finset.range (n + 1),
        ((m + k).choose k : ℤ) * (Nat.stirlingFirst n (m + k) : ℤ) * a ^ m := by
  rw [Polynomial.taylor_coeff]
  have hdegree := Polynomial.natDegree_hasseDeriv_le (zagStirlingPolynomial n) k
  have hrange : (Polynomial.hasseDeriv k (zagStirlingPolynomial n)).natDegree < n + 1 := by
    have hp := zagStirlingPolynomial_natDegree_le n
    omega
  rw [Polynomial.eval_eq_sum_range' hrange]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.hasseDeriv_coeff, zagStirlingPolynomial_coeff]

private theorem zagOddDifferenceSum (n : ℕ) (A : ℕ → ℤ)
    (hzero : ∀ d < n + 1, n + 2 ≤ 2 * d + 1 → A (2 * d + 1) = 0) :
    (∑ m ∈ Finset.range (n + 2), A m * (1 - (-1 : ℤ) ^ m)) =
      2 * ∑ d : Fin (n + 1), A (2 * d.val + 1) := by
  classical
  let s := (Finset.range (n + 2)).filter Odd
  let t := (Finset.range (n + 1)).filter fun d => 2 * d + 1 < n + 2
  have heven :
      ∑ m ∈ (Finset.range (n + 2)).filter (fun m => ¬Odd m),
          A m * (1 - (-1 : ℤ) ^ m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hmEven : Even m := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hm).2
    rw [hmEven.neg_one_pow, sub_self, mul_zero]
  have hodd :
      ∑ m ∈ s, A m = ∑ d ∈ t, A (2 * d + 1) := by
    apply Finset.sum_bij (fun m _ => m / 2)
    · intro m hm
      have hmRange := (Finset.mem_filter.mp hm).1
      have hmLt := Finset.mem_range.mp hmRange
      have hmOdd := (Finset.mem_filter.mp hm).2
      have hmEq := Nat.two_mul_div_two_add_one_of_odd hmOdd
      rw [two_mul] at hmEq
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_range.mpr
        omega
      · rw [two_mul, hmEq]
        exact hmLt
    · intro a ha b hb hab
      have haEq := Nat.two_mul_div_two_add_one_of_odd (Finset.mem_filter.mp ha).2
      have hbEq := Nat.two_mul_div_two_add_one_of_odd (Finset.mem_filter.mp hb).2
      omega
    · intro d hd
      have hdRange := (Finset.mem_filter.mp hd).1
      have hdBound := (Finset.mem_filter.mp hd).2
      refine ⟨2 * d + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdBound, ?_⟩, ?_⟩
      · exact ⟨d, by omega⟩
      · omega
    · intro m hm
      have hmEq := Nat.two_mul_div_two_add_one_of_odd (Finset.mem_filter.mp hm).2
      rw [hmEq]
  have htail :
      ∑ d ∈ t, A (2 * d + 1) =
        ∑ d ∈ Finset.range (n + 1), A (2 * d + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
      (fun d => 2 * d + 1 < n + 2) (fun d => A (2 * d + 1))]
    change ∑ d ∈ t, A (2 * d + 1) =
      ∑ d ∈ t, A (2 * d + 1) +
        ∑ d ∈ (Finset.range (n + 1)).filter (fun d => ¬2 * d + 1 < n + 2),
          A (2 * d + 1)
    have hz :
        ∑ d ∈ (Finset.range (n + 1)).filter (fun d => ¬2 * d + 1 < n + 2),
          A (2 * d + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hdNot := (Finset.mem_filter.mp hd).2
      exact hzero d (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
        (by rw [two_mul] at hdNot ⊢; omega)
    rw [hz, add_zero]
  calc
    _ = (∑ m ∈ s, A m * (1 - (-1 : ℤ) ^ m)) + 0 := by
      rw [← heven, Finset.sum_filter_add_sum_filter_not]
    _ = ∑ m ∈ s, 2 * A m := by
      simp only [add_zero]
      apply Finset.sum_congr rfl
      intro m hm
      have hmOdd := (Finset.mem_filter.mp hm).2
      rw [hmOdd.neg_one_pow]
      ring
    _ = 2 * ∑ m ∈ s, A m := by rw [Finset.mul_sum]
    _ = 2 * ∑ d ∈ t, A (2 * d + 1) := by rw [hodd]
    _ = 2 * ∑ d ∈ Finset.range (n + 1), A (2 * d + 1) := by rw [htail]
    _ = 2 * ∑ d : Fin (n + 1), A (2 * d.val + 1) := by
      rw [Finset.sum_range]

private theorem zagStirlingPolynomial_succ (n : ℕ) :
    zagStirlingPolynomial (n + 1) =
      zagStirlingPolynomial n * (Polynomial.X + Polynomial.C (n : ℤ)) := by
  rw [zagStirlingPolynomial, Finset.prod_range_succ]
  rfl

private theorem zagStirlingPolynomial_taylor_one_two_step (m : ℕ) :
    Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial (m + 2)) =
      Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial m) *
        (Polynomial.X + Polynomial.C (m + 1 : ℤ)) *
        (Polynomial.X + Polynomial.C (m + 2 : ℤ)) := by
  rw [show m + 2 = (m + 1) + 1 by omega, zagStirlingPolynomial_succ,
    zagStirlingPolynomial_succ]
  simp only [Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  push_cast
  simp only [Polynomial.C_add, Polynomial.C_1, Polynomial.C_ofNat]
  ring_nf

private theorem zagStirlingPolynomial_taylor_neg_one_two_step (m : ℕ) :
    Polynomial.taylor (-1 : ℤ) (zagStirlingPolynomial (m + 2)) =
      (Polynomial.X - Polynomial.C 1) * Polynomial.X *
        Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial m) := by
  induction m with
  | zero =>
      norm_num [zagStirlingPolynomial, Finset.prod_range_succ, Polynomial.taylor_apply]
      ring_nf
  | succ m ih =>
      conv_lhs =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, zagStirlingPolynomial_succ]
      conv_rhs =>
        rw [zagStirlingPolynomial_succ]
      simp only [Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp] at ih ⊢
      rw [ih]
      push_cast
      simp only [Polynomial.C_add, Polynomial.C_neg, Polynomial.C_1,
        Polynomial.C_ofNat]
      ring_nf

private theorem zagStirlingPolynomial_taylor_sub (m : ℕ) :
    Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial (m + 2)) -
        Polynomial.taylor (-1 : ℤ) (zagStirlingPolynomial (m + 2)) =
      Polynomial.C (m + 2 : ℤ) *
        (Polynomial.C 2 * Polynomial.X + Polynomial.C (m + 1 : ℤ)) *
        Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial m) := by
  rw [zagStirlingPolynomial_taylor_one_two_step,
    zagStirlingPolynomial_taylor_neg_one_two_step]
  simp only [Polynomial.C_add, Polynomial.C_1, Polynomial.C_ofNat]
  ring_nf

private theorem zagX_mul_stirlingPolynomial_taylor_one (m : ℕ) :
    Polynomial.X * Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial m) =
      zagStirlingPolynomial (m + 1) := by
  induction m with
  | zero => simp [zagStirlingPolynomial, Polynomial.taylor_apply]
  | succ m ih =>
    rw [zagStirlingPolynomial_succ]
    simp only [Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp] at ih ⊢
    rw [← mul_assoc, ih]
    conv_rhs =>
      rw [show m + 1 + 1 = (m + 1) + 1 by rfl, zagStirlingPolynomial_succ]
    push_cast
    simp only [Polynomial.C_add, Polynomial.C_1]
    ring

private theorem zagStirlingPolynomial_taylor_one_coeff (m k : ℕ) :
    (Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial m)).coeff k =
      (Nat.stirlingFirst (m + 1) (k + 1) : ℤ) := by
  calc
    _ = (Polynomial.X *
        Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial m)).coeff (k + 1) :=
      (Polynomial.coeff_X_mul _ k).symm
    _ = (zagStirlingPolynomial (m + 1)).coeff (k + 1) := by
      rw [zagX_mul_stirlingPolynomial_taylor_one]
    _ = _ := zagStirlingPolynomial_coeff _ _

private theorem zagStirlingPolynomial_taylor_sub_coeff_rhs (m k : ℕ) :
    (Polynomial.C (m + 2 : ℤ) *
        (Polynomial.C 2 * Polynomial.X + Polynomial.C (m + 1 : ℤ)) *
        Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial m)).coeff k =
      (m + 2 : ℤ) *
        (2 * (Nat.stirlingFirst (m + 1) k : ℤ) +
          (m + 1 : ℤ) * (Nat.stirlingFirst (m + 1) (k + 1) : ℤ)) := by
  have hpoly :
      Polynomial.C (m + 2 : ℤ) *
          (Polynomial.C 2 * Polynomial.X + Polynomial.C (m + 1 : ℤ)) *
          Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial m) =
        Polynomial.C (m + 2 : ℤ) *
          (Polynomial.C 2 * zagStirlingPolynomial (m + 1) +
            Polynomial.C (m + 1 : ℤ) *
              Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial m)) := by
    rw [← zagX_mul_stirlingPolynomial_taylor_one m]
    ring
  rw [hpoly, Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, zagStirlingPolynomial_coeff,
    zagStirlingPolynomial_taylor_one_coeff]

private theorem zagStirlingPolynomial_taylor_sub_coeff_lhs
    (m k : ℕ) (hk : 0 < k) :
    (Polynomial.taylor (1 : ℤ) (zagStirlingPolynomial (m + 2)) -
        Polynomial.taylor (-1 : ℤ) (zagStirlingPolynomial (m + 2))).coeff (k - 1) =
      2 * ((k : ℤ) * (Nat.stirlingFirst (m + 2) k : ℤ) +
        ∑ d : Fin (m + 1),
          ((k + 2 * (d.val + 1)).choose (k - 1) : ℤ) *
            (Nat.stirlingFirst (m + 2) (k + 2 * (d.val + 1)) : ℤ)) := by
  let A : ℕ → ℤ := fun r =>
    ((r + (k - 1)).choose (k - 1) : ℤ) *
      (Nat.stirlingFirst (m + 2) (r + (k - 1)) : ℤ)
  have hzero : ∀ d < m + 1 + 1, m + 1 + 2 ≤ 2 * d + 1 → A (2 * d + 1) = 0 := by
    intro d hd hdLarge
    have hlt : m + 2 < 2 * d + 1 + (k - 1) := by omega
    simp only [A, Nat.stirlingFirst_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  have hdiff := zagOddDifferenceSum (m + 1) A hzero
  rw [Polynomial.coeff_sub, zagStirlingPolynomial_taylor_coeff,
    zagStirlingPolynomial_taylor_coeff, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ x ∈ Finset.range (m + 2 + 1),
          (((x + (k - 1)).choose (k - 1) : ℤ) *
                (Nat.stirlingFirst (m + 2) (x + (k - 1)) : ℤ) * 1 ^ x -
            ((x + (k - 1)).choose (k - 1) : ℤ) *
                (Nat.stirlingFirst (m + 2) (x + (k - 1)) : ℤ) * (-1) ^ x)) =
        ∑ x ∈ Finset.range (m + 1 + 2), A x * (1 - (-1) ^ x) := by
    apply Finset.sum_congr
    · congr
    · intro x hx
      dsimp only [A]
      simp only [one_pow]
      ring
  rw [hsum, hdiff]
  rw [Fin.sum_univ_succ]
  have hhead : A 1 = (k : ℤ) * (Nat.stirlingFirst (m + 2) k : ℤ) := by
    have hkEq : 1 + (k - 1) = k := by omega
    have hkSucc : (k - 1) + 1 = k := by omega
    have hchoose : k.choose (k - 1) = k := by
      calc
        _ = ((k - 1) + 1).choose (k - 1) := by rw [hkSucc]
        _ = (k - 1) + 1 := Nat.choose_succ_self_right (k - 1)
        _ = k := hkSucc
    dsimp only [A]
    rw [hkEq, hchoose]
  simp only [Fin.val_zero, mul_zero, zero_add, Fin.val_succ]
  rw [hhead]
  apply congrArg (fun z : ℤ => 2 * z)
  apply congrArg (fun z : ℤ =>
    (k : ℤ) * (Nat.stirlingFirst (m + 2) k : ℤ) + z)
  apply Finset.sum_congr rfl
  intro d hd
  dsimp only [A]
  have hindex : 2 * (d.val + 1) + 1 + (k - 1) =
      k + 2 * (d.val + 1) := by omega
  rw [hindex]

private theorem zagTwo_mul_choose_two (n : ℕ) :
    2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      cases n with
      | zero => simp
      | succ m =>
          rw [Nat.succ_sub_one] at ih
          simp only [Nat.succ_sub_one]
          nlinarith

private theorem zagStirlingFirst_recurrence
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) :
    (n + 1 - k) * Nat.stirlingFirst (n + 1) k =
      (∑ d : Fin n,
        (k + 2 * (d.val + 1)).choose (k - 1) *
          Nat.stirlingFirst (n + 1) (k + 2 * (d.val + 1))) +
        (n + 1).choose 2 * Nat.stirlingFirst n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpoly := congrArg (fun p : Polynomial ℤ => p.coeff (k - 1))
    (zagStirlingPolynomial_taylor_sub m)
  rw [zagStirlingPolynomial_taylor_sub_coeff_lhs m k hk,
    zagStirlingPolynomial_taylor_sub_coeff_rhs] at hpoly
  norm_cast at hpoly
  have hkSucc : (k - 1) + 1 = k := by omega
  rw [hkSucc] at hpoly
  have hstirling : Nat.stirlingFirst (m + 1 + 1) k =
      (m + 1) * Nat.stirlingFirst (m + 1) k +
        Nat.stirlingFirst (m + 1) (k - 1) := by
    calc
      _ = Nat.stirlingFirst (m + 1 + 1) ((k - 1) + 1) := by rw [hkSucc]
      _ = (m + 1) * Nat.stirlingFirst (m + 1) ((k - 1) + 1) +
          Nat.stirlingFirst (m + 1) (k - 1) :=
        Nat.stirlingFirst_succ_succ (m + 1) (k - 1)
      _ = _ := by rw [hkSucc]
  have hchoose := zagTwo_mul_choose_two (m + 1 + 1)
  rw [Nat.succ_sub_one] at hchoose
  have hsub : m + 1 + 1 - k + k = m + 1 + 1 := by omega
  nlinarith

theorem zagCyclePairs_card_eq_zero_of_lt (n k : ℕ) (hnk : n < k) :
    Nat.card (ZagCyclePairs n k) = 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  constructor
  intro p
  have hle := zagCycleQuotientCount_le (p.1.1 * p.1.2)
  rw [p.2.2.2] at hle
  omega

theorem zagCyclePairs_cross_mul_gap
    (n r : ℕ) (hn : 0 < n) (k : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (hgap : n - k = 2 * r) :
    (n + 1).choose 2 * Nat.card (ZagCyclePairs n k) =
      (n - 1).factorial * Nat.stirlingFirst (n + 1) k := by
  induction r using Nat.strong_induction_on generalizing k with
  | h r ih =>
      have hparity : Even (n - k) := ⟨r, by omega⟩
      have hpairs := zagCyclePairs_recurrence n k hn hk hkn hparity
      have hstirling := zagStirlingFirst_recurrence n k hn hk hkn
      let C := (n + 1).choose 2
      let F := (n - 1).factorial
      let pairSum := ∑ d : Fin n,
        (k + 2 * (d.val + 1)).choose (k - 1) *
          Nat.card (ZagCyclePairs n (k + 2 * (d.val + 1)))
      let stirlingSum := ∑ d : Fin n,
        (k + 2 * (d.val + 1)).choose (k - 1) *
          Nat.stirlingFirst (n + 1) (k + 2 * (d.val + 1))
      have hsum : C * pairSum = F * stirlingSum := by
        dsimp only [pairSum, stirlingSum]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        let j := k + 2 * (d.val + 1)
        by_cases hjn : j ≤ n
        · have hjk : k < j := by dsimp only [j]; omega
          have hjgap : n - j = 2 * (r - (d.val + 1)) := by
            dsimp only [j]
            omega
          have hjr : r - (d.val + 1) < r := by omega
          have hjformula := ih (r - (d.val + 1)) hjr j (by omega) hjn hjgap
          dsimp only [C, F]
          dsimp only [j] at hjformula
          nlinarith
        · have hnj : n + 1 < j := by
            dsimp only [j]
            omega
          rw [zagCyclePairs_card_eq_zero_of_lt n j (by omega),
            Nat.stirlingFirst_eq_zero_of_lt hnj]
          simp
      dsimp only [C, F, pairSum, stirlingSum] at hsum
      apply Nat.mul_left_cancel (by omega : 0 < n + 1 - k)
      nlinarith

theorem zagCyclePairs_cross_mul
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)
    (hparity : Even (n - k)) :
    (n + 1).choose 2 * Nat.card (ZagCyclePairs n k) =
      (n - 1).factorial * Nat.stirlingFirst (n + 1) k := by
  obtain ⟨r, hr⟩ := hparity
  apply zagCyclePairs_cross_mul_gap n r hn k hk hkn
  omega

/--
Zagier's formula for the probability that the product of two uniformly chosen cyclic
permutations of `Fin n` has exactly `k` cycles:
`(1 + (-1) ^ (n - k)) / Nat.factorial (n + 1) * Nat.stirlingFirst (n + 1) k`.
Cyclicity is encoded as cycle-type-plus-fixed-points count equal to one.

Source: R. Cori and G. Hetyei, *On Reduced Unicellular Hypermonopoles*, Journal of
Integer Sequences 28 (2025), Article 25.3.3, Theorem [Zagier], lines 351-359,
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Hetyei/hetyei2.tex>, quoting D. Zagier.

Proof: We formalize the plane-permutation transposition and reflection bijections of
Chen and Reidys, arXiv:1502.07674, lines 786-1074, and their specialization to Zagier's
recurrence, lines 1167-1370. A generating-polynomial coefficient identity supplies the
matching Stirling recurrence; descending induction on the cycle count finishes.

Proves `Wanted` entry `zagier_probability_product_two_cyclic_permutations`.
-/
theorem zagier_probability_product_two_cyclic_permutations
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) :
    ((Fintype.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        Multiset.card p.1.cycleType + Fintype.card (Function.fixedPoints p.1) = 1 ∧
        Multiset.card p.2.cycleType + Fintype.card (Function.fixedPoints p.2) = 1 ∧
        Multiset.card (p.1 * p.2).cycleType +
            Fintype.card (Function.fixedPoints (p.1 * p.2)) = k}) : ℚ) /
      ((Fintype.card {σ : Equiv.Perm (Fin n) //
          Multiset.card σ.cycleType + Fintype.card (Function.fixedPoints σ) = 1}) : ℚ) ^ 2 =
      (1 + (-1 : ℚ) ^ (n - k)) / Nat.factorial (n + 1) *
        Nat.stirlingFirst (n + 1) k := by
  have hnum :
      Fintype.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
          Multiset.card p.1.cycleType +
              Fintype.card (Function.fixedPoints p.1) = 1 ∧
          Multiset.card p.2.cycleType +
              Fintype.card (Function.fixedPoints p.2) = 1 ∧
          Multiset.card (p.1 * p.2).cycleType +
              Fintype.card (Function.fixedPoints (p.1 * p.2)) = k} =
        Nat.card (ZagCyclePairs n k) := by
    let E :
        {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
          Multiset.card p.1.cycleType +
              Fintype.card (Function.fixedPoints p.1) = 1 ∧
          Multiset.card p.2.cycleType +
              Fintype.card (Function.fixedPoints p.2) = 1 ∧
          Multiset.card (p.1 * p.2).cycleType +
              Fintype.card (Function.fixedPoints (p.1 * p.2)) = k} ≃
          ZagCyclePairs n k :=
      Equiv.subtypeEquivProp (funext fun p => propext (by
        simp only [cycleQuotientCount_eq]))
    calc
      _ = Fintype.card (ZagCyclePairs n k) := Fintype.card_congr E
      _ = Nat.card (ZagCyclePairs n k) := Nat.card_eq_fintype_card.symm
  rw [zagCard_fullCycles n hn]
  by_cases hparity : Even (n - k)
  · rw [hnum, hparity.neg_one_pow]
    norm_num
    have hcross := zagCyclePairs_cross_mul n k hn hk hkn hparity
    have hchoose := zagTwo_mul_choose_two (n + 1)
    rw [Nat.succ_sub_one] at hchoose
    have hfactorial :
        (n + 1).factorial = (n + 1) * n * (n - 1).factorial := by
      have hnEq : n - 1 + 1 = n := by omega
      rw [Nat.factorial_succ]
      conv_lhs =>
        enter [2]
        rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      rw [hnEq]
      simp only [mul_assoc]
    have hchooseQ :
        (2 : ℚ) * (n + 1).choose 2 = (n + 1) * n := by
      exact_mod_cast hchoose
    have hfactorialQ :
        ((n + 1).factorial : ℚ) = (n + 1) * n * (n - 1).factorial := by
      exact_mod_cast hfactorial
    have hcrossQ :
        ((n + 1).choose 2 : ℚ) * Nat.card (ZagCyclePairs n k) =
          (n - 1).factorial * Nat.stirlingFirst (n + 1) k := by
      exact_mod_cast hcross
    rw [Nat.card_eq_fintype_card] at hcrossQ
    have hsmallFactorial : ((n - 1).factorial : ℚ) ≠ 0 := by positivity
    have hlargeFactorial : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    calc
      (Fintype.card (ZagCyclePairs n k) : ℚ) * (n + 1).factorial =
          Fintype.card (ZagCyclePairs n k) *
            (((n + 1) * n) * (n - 1).factorial) := by rw [hfactorialQ]
      _ = Fintype.card (ZagCyclePairs n k) *
            ((2 * (n + 1).choose 2) * (n - 1).factorial) := by rw [hchooseQ]
      _ = 2 * ((n + 1).choose 2 * Fintype.card (ZagCyclePairs n k)) *
            (n - 1).factorial := by ring
      _ = 2 * ((n - 1).factorial * Nat.stirlingFirst (n + 1) k) *
            (n - 1).factorial := by rw [hcrossQ]
      _ = ((n - 1).factorial : ℚ) ^ 2 * 2 *
            Nat.stirlingFirst (n + 1) k := by ring
  · have hodd : Odd (n - k) := Nat.not_even_iff_odd.mp hparity
    rw [zagCard_cyclePairs_eq_zero_of_odd n k hodd, hodd.neg_one_pow]
    norm_num

end MetaMathlibExt
