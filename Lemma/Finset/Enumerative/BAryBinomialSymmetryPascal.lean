module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.BAryBinomialCoefficient
public import Lemma.Finset.Enumerative.BAryBinomialCoefficient
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[bAryBinomialCoefficient_eq_prod_div_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma main
  {b n k L : ℕ}
-- given
  (hb : 2 ≤ b)
  (hn : n < b ^ L)
  (hk : k < b ^ L) :
-- imply
  bAryBinomialCoefficient b n k hb =
    ∏ i ∈ Finset.range L, Nat.choose ((n / b ^ i) % b) ((k / b ^ i) % b) := by
-- proof
  rw [bAryBinomialCoefficient_eq_prod_getD b n k hb ((Nat.digits_length_le_iff (by omega) n).mpr hn)
    ((Nat.digits_length_le_iff (by omega) k).mpr hk)]
  simp only [Nat.getD_digits _ _ hb]


/--
[bAryBinomialCoefficient_eq_prod_div_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.bAryBinomialCoefficient_eq_prod_div_pow := @_root_.main


/--
[lt_base_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma lt_base_pow_path (b : ℕ) (hb : 2 ≤ b) (N L : ℕ) (h : N ≤ L) : N < b ^ L :=
  lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.pow_le_pow_right (by omega) h)


/--
[lt_base_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.lt_base_pow := @_root_.lt_base_pow_path


/--
[tail_digits](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma tail_digits_path (b : ℕ) (hb : 2 ≤ b) (N K j : ℕ) (h : N + K ≤ j) :
  (N / b ^ j) % b = 0 ∧ (K / b ^ j) % b = 0 := by
  have h2 := Nat.lt_two_pow_self (n := j)
  have hpb : 2 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb j
  have hN : N / b ^ j = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
  have hK : K / b ^ j = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
  simp [hN, hK]


/--
[tail_digits](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.tail_digits := @_root_.tail_digits_path


/--
[bary_zero_right](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma bary_zero_right_path (b : ℕ) (hb : 2 ≤ b) (N : ℕ) :
  bAryBinomialCoefficient b N 0 hb = 1 := by
  rw [main b N 0 hb (lt_base_pow_path b hb N N le_rfl)
    (lt_base_pow_path b hb 0 N (Nat.zero_le N))]
  simp [Nat.choose_zero_right]


/--
[bary_zero_right](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.bary_zero_right := @_root_.bary_zero_right_path


/--
[bary_split](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma bary_split_path (b : ℕ) (hb : 2 ≤ b) (N K : ℕ) :
  bAryBinomialCoefficient b N K hb
    = Nat.choose (N % b) (K % b) * bAryBinomialCoefficient b (N / b) (K / b) hb := by
  have hNb := Nat.div_le_self N b
  have hKb := Nat.div_le_self K b
  rw [main b N K hb (lt_base_pow_path b hb N (N + K + 1) (by omega))
    (lt_base_pow_path b hb K (N + K + 1) (by omega)),
    main b (N / b) (K / b) hb
      (lt_base_pow_path b hb (N / b) (N + K) (by omega)) (lt_base_pow_path b hb (K / b) (N + K) (by omega)),
    Finset.prod_range_succ', mul_comm]
  simp only [pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]


/--
[bary_split](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.bary_split := @_root_.bary_split_path


/--
[sub_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma sub_decomp_path (b N K : ℕ) (hKN : K ≤ N) (hle : K % b ≤ N % b) :
  N - K = b * (N / b - K / b) + (N % b - K % b) := by
  have hN := Nat.div_add_mod N b
  have hK := Nat.div_add_mod K b
  have hq : K / b ≤ N / b := Nat.div_le_div_right hKN
  have hmul : b * (K / b) ≤ b * (N / b) := Nat.mul_le_mul_left b hq
  have hdist : b * (N / b) - b * (K / b) = b * (N / b - K / b) := by
    rw [Nat.mul_sub]
  have hthis : N - K = (b * (N / b) + N % b) - (b * (K / b) + K % b) := by
    rw [hN, hK]
  have hcalc : b * (N / b) + N % b - (b * (K / b) + K % b)
    = (b * (N / b) - b * (K / b)) + (N % b - K % b) := by omega
  rw [hthis, hcalc, hdist]


/--
[sub_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.sub_decomp := @_root_.sub_decomp_path


/--
[sub_mod_of_digit_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma sub_mod_of_digit_le_path (b : ℕ) (hb : 0 < b) (N K : ℕ) (hKN : K ≤ N)
  (hle : K % b ≤ N % b) : (N - K) % b = N % b - K % b := by
  have hd := sub_decomp_path b N K hKN hle
  have hlt : N % b - K % b < b := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hb)
  rw [hd, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]


/--
[sub_mod_of_digit_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.sub_mod_of_digit_le := @_root_.sub_mod_of_digit_le_path


/--
[sub_div_of_digit_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma sub_div_of_digit_le_path (b : ℕ) (hb : 0 < b) (N K : ℕ) (hKN : K ≤ N)
  (hle : K % b ≤ N % b) : (N - K) / b = N / b - K / b := by
  have hd := sub_decomp_path b N K hKN hle
  have hlt : N % b - K % b < b := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hb)
  have hz : (N % b - K % b) / b = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hlt)
  rw [hd, add_comm, Nat.add_mul_div_left _ _ hb, hz, zero_add]


/--
[sub_div_of_digit_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.sub_div_of_digit_le := @_root_.sub_div_of_digit_le_path


/--
[digit_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma digit_sub_path (b : ℕ) (hb : 2 ≤ b) :
  ∀ (i : ℕ) (N K : ℕ), K ≤ N → (∀ j, (K / b ^ j) % b ≤ (N / b ^ j) % b) →
    ((N - K) / b ^ i) % b = (N / b ^ i) % b - (K / b ^ i) % b := by
  have hb0 : 0 < b := by omega
  intro i
  induction i with
  | zero =>
    intro N K hKN hdig
    simp only [pow_zero, Nat.div_one]
    exact sub_mod_of_digit_le_path b hb0 N K hKN (by simpa using hdig 0)
  | succ i ih =>
    intro N K hKN hdig
    have e1 : b ^ (i + 1) = b * b ^ i := pow_succ' b i
    have hle0 : K % b ≤ N % b := by have h := hdig 0; simpa using h
    have hq : (N - K) / b = N / b - K / b :=
      sub_div_of_digit_le_path b hb0 N K hKN hle0
    have hKN' : K / b ≤ N / b := Nat.div_le_div_right hKN
    have hdig' : ∀ j, ((K / b) / b ^ j) % b ≤ ((N / b) / b ^ j) % b := by
      intro j
      have e2 : b ^ (j + 1) = b * b ^ j := pow_succ' b j
      have h := hdig (j + 1)
      rwa [e2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
    rw [e1, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, hq]
    exact ih (N / b) (K / b) hKN' hdig'


/--
[digit_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.digit_sub := @_root_.digit_sub_path


/--
[bary_ne_zero_digits](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma bary_ne_zero_digits_path (b : ℕ) (hb : 2 ≤ b) (N K : ℕ)
  (h : bAryBinomialCoefficient b N K hb ≠ 0) (i : ℕ) :
  (K / b ^ i) % b ≤ (N / b ^ i) % b := by
  rw [main b N K hb (lt_base_pow_path b hb N (N + K + 1) (by omega))
    (lt_base_pow_path b hb K (N + K + 1) (by omega))] at h
  by_cases hle : (K / b ^ i) % b ≤ (N / b ^ i) % b
  · exact hle
  · exfalso
    have hlt : (N / b ^ i) % b < (K / b ^ i) % b := lt_of_not_ge hle
    obtain hi | hi := lt_or_ge i (N + K + 1)
    · have h0 : Nat.choose ((N / b ^ i) % b) ((K / b ^ i) % b) = 0 :=
      Nat.choose_eq_zero_of_lt hlt
      have hmem : i ∈ Finset.range (N + K + 1) := Finset.mem_range.mpr hi
      exact h (Finset.prod_eq_zero hmem h0)
    · obtain ⟨h1, h2⟩ := tail_digits_path b hb N K i (by omega)
      omega


/--
[bary_ne_zero_digits](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.bary_ne_zero_digits := @_root_.bary_ne_zero_digits_path


/--
[bary_symm_of_digits](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma bary_symm_of_digits_path (b : ℕ) (hb : 2 ≤ b) (N J : ℕ) (hJN : J ≤ N)
  (hdig : ∀ j, (J / b ^ j) % b ≤ (N / b ^ j) % b) :
  bAryBinomialCoefficient b N J hb = bAryBinomialCoefficient b N (N - J) hb := by
  have hdig2 : ∀ j, ((N - J) / b ^ j) % b = (N / b ^ j) % b - (J / b ^ j) % b :=
    fun j => digit_sub_path b hb j N J hJN hdig
  have hN := lt_base_pow_path b hb N N le_rfl
  rw [main b N J hb hN (lt_base_pow_path b hb J N hJN),
    main b N (N - J) hb hN
      (lt_base_pow_path b hb (N - J) N (by omega))]
  apply Finset.prod_congr rfl
  intro x _
  rw [hdig2 x]
  exact (Nat.choose_symm (hdig x)).symm


/--
[bary_symm_of_digits](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.bary_symm_of_digits := @_root_.bary_symm_of_digits_path


/--
[bAryBinomialCoefficient_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma bAryBinomialCoefficient_symm_path
  {b n k : ℕ}
-- given
  (hb : 2 ≤ b)
  (hkn : k ≤ n) :
-- imply
  bAryBinomialCoefficient b n k hb = bAryBinomialCoefficient b n (n - k) hb := by
-- proof
  by_cases hzero : bAryBinomialCoefficient b n k hb = 0
  · have h2 : bAryBinomialCoefficient b n (n - k) hb = 0 := by
    by_contra hne
    have hdig := fun j => bary_ne_zero_digits_path b hb n (n - k) hne j
    have hle : n - k ≤ n := Nat.sub_le n k
    have heq := bary_symm_of_digits_path b hb n (n - k) hle hdig
    have hnk : n - (n - k) = k := Nat.sub_sub_self hkn
    rw [hnk] at heq
    exact hne (heq.trans hzero)
    rw [hzero, h2]
  · exact bary_symm_of_digits_path b hb n k hkn
    (fun j => bary_ne_zero_digits_path b hb n k hzero j)


/--
[bAryBinomialCoefficient_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.bAryBinomialCoefficient_symm := @_root_.bAryBinomialCoefficient_symm_path


/--
[pred_div_mod](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma pred_div_mod_path (b : ℕ) (hb : 2 ≤ b) (N : ℕ) (hN : 0 < N) (h : N % b ≠ 0) :
  (N - 1) / b = N / b ∧ (N - 1) % b = N % b - 1 := by
  have hb0 : 0 < b := by omega
  have h1b : 1 % b = 1 := Nat.mod_eq_of_lt (by omega)
  have h1d : 1 / b = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
  have hle1 : 1 % b ≤ N % b := by rw [h1b]; omega
  have hd := sub_decomp_path b N 1 hN hle1
  rw [h1d, Nat.sub_zero, h1b] at hd
  have hlt : N % b - 1 < b := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hb0)
  constructor
  · rw [hd, add_comm, Nat.add_mul_div_left _ _ hb0,
    Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add]
  · rw [hd, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]


/--
[pred_div_mod](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.pred_div_mod := @_root_.pred_div_mod_path


/--
[pred_div_mod_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma pred_div_mod_zero_path (b : ℕ) (hb : 2 ≤ b) (N : ℕ) (hN : 0 < N)
  (h : N % b = 0) :
  (N - 1) / b = N / b - 1 ∧ (N - 1) % b = b - 1 := by
  have hb0 : 0 < b := by omega
  have hNN : N = b * (N / b) + N % b := (Nat.div_add_mod N b).symm
  have hQ' : 0 < N / b := by
    by_contra hc
    have hz : N / b = 0 := Nat.le_zero.mp (le_of_not_gt hc)
    rw [hz, h, Nat.mul_zero, Nat.add_zero] at hNN
    omega
  obtain ⟨Q, hQ⟩ : ∃ Q, N / b = Q + 1 := ⟨N / b - 1, by omega⟩
  have hmul : b * (Q + 1) = b * Q + b := by rw [mul_add, mul_one]
  have hdecomp : N - 1 = b * Q + (b - 1) := by
    rw [h, hQ, Nat.add_zero, hmul] at hNN
    omega
  have hlt : b - 1 < b := by omega
  have hQb : N / b - 1 = Q := by omega
  constructor
  · rw [hdecomp, add_comm, Nat.add_mul_div_left _ _ hb0,
    Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add, hQb]
  · rw [hdecomp, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]


/--
[pred_div_mod_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.pred_div_mod_zero := @_root_.pred_div_mod_zero_path


/--
[bary_pascal_all](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma bary_pascal_all_path (b : ℕ) (hb : 2 ≤ b) :
  ∀ N K : ℕ, K ≤ N → 0 < K → 0 < N → bAryBinomialCoefficient b N K hb ≠ 0 →
    bAryBinomialCoefficient b N K hb =
      bAryBinomialCoefficient b (N - 1) (K - 1) hb + bAryBinomialCoefficient b (N - 1) K hb := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro K hKN hK hN hne
    have hb0 : 0 < b := by omega
    have hdig : ∀ j, (K / b ^ j) % b ≤ (N / b ^ j) % b :=
      fun j => bary_ne_zero_digits_path b hb N K hne j
    have hnb : K % b ≤ N % b := by have h := hdig 0; simpa using h
    have eNK : bAryBinomialCoefficient b N K hb
      = Nat.choose (N % b) (K % b) * bAryBinomialCoefficient b (N / b) (K / b) hb :=
      bary_split_path b hb N K
    by_cases hmodN : N % b = 0
    · -- Case B: N has trailing zero in base b; use induction on the quotient.
      have hmodK0 : K % b = 0 := by omega
      have hN1 := pred_div_mod_zero_path b hb N hN hmodN
      have hK1 := pred_div_mod_zero_path b hb K hK hmodK0
      have hNb : 0 < N / b := by
        by_contra hc
        have hz : N / b = 0 := Nat.le_zero.mp (le_of_not_gt hc)
        have hNN : N = b * (N / b) + N % b := (Nat.div_add_mod N b).symm
        rw [hz, hmodN, Nat.mul_zero, Nat.add_zero] at hNN
        omega
      have hKb : 0 < K / b := by
        by_contra hc
        have hz : K / b = 0 := Nat.le_zero.mp (le_of_not_gt hc)
        have hKK : K = b * (K / b) + K % b := (Nat.div_add_mod K b).symm
        rw [hz, hmodK0, Nat.mul_zero, Nat.add_zero] at hKK
        omega
      have hF' : bAryBinomialCoefficient b (N / b) (K / b) hb ≠ 0 := by
        have h := hne
        rwa [eNK, hmodN, hmodK0, Nat.choose_zero_right, one_mul] at h
      have hlt : N / b < N := Nat.div_lt_self hN (by omega)
      have hle : K / b ≤ N / b := Nat.div_le_div_right hKN
      have hih := ih (N / b) hlt (K / b) hle hKb hNb hF'
      have e1 : bAryBinomialCoefficient b (N - 1) (K - 1) hb
        = bAryBinomialCoefficient b (N / b - 1) (K / b - 1) hb := by
        rw [bary_split_path b hb (N - 1) (K - 1), hN1.2, hK1.2, hN1.1, hK1.1,
          Nat.choose_self, one_mul]
      have e2 : bAryBinomialCoefficient b (N - 1) K hb
        = bAryBinomialCoefficient b (N / b - 1) (K / b) hb := by
        rw [bary_split_path b hb (N - 1) K, hN1.2, hN1.1, hmodK0,
          Nat.choose_zero_right, one_mul]
      rwa [eNK, hmodN, hmodK0, Nat.choose_zero_right, one_mul, e1, e2]
    · -- Case A: lowest digit of N is nonzero.
      have hN1 := pred_div_mod_path b hb N hN hmodN
      by_cases hmodK : K % b = 0
      · -- A2: K has trailing zero; first summand vanishes.
        have hK1 := pred_div_mod_zero_path b hb K hK hmodK
        have e1 : bAryBinomialCoefficient b (N - 1) (K - 1) hb = 0 := by
          rw [bary_split_path b hb (N - 1) (K - 1), hN1.2, hK1.2, hN1.1, hK1.1]
          have hlt2 : N % b - 1 < b - 1 := by
            have hm := Nat.mod_lt N hb0
            omega
          rw [Nat.choose_eq_zero_of_lt hlt2, zero_mul]
        have e2 : bAryBinomialCoefficient b (N - 1) K hb
          = bAryBinomialCoefficient b (N / b) (K / b) hb := by
          rw [bary_split_path b hb (N - 1) K, hN1.2, hN1.1, hmodK,
            Nat.choose_zero_right, one_mul]
        rw [eNK, e1, e2, hmodK, Nat.choose_zero_right, one_mul, zero_add]
      · -- A1: ordinary Pascal on the lowest digits.
        have hK1 := pred_div_mod_path b hb K hK hmodK
        have e1 : bAryBinomialCoefficient b (N - 1) (K - 1) hb
          = Nat.choose (N % b - 1) (K % b - 1) *
            bAryBinomialCoefficient b (N / b) (K / b) hb := by
          rw [bary_split_path b hb (N - 1) (K - 1), hN1.2, hK1.2, hN1.1, hK1.1]
        have e2 : bAryBinomialCoefficient b (N - 1) K hb
          = Nat.choose (N % b - 1) (K % b) * bAryBinomialCoefficient b (N / b) (K / b) hb := by
          rw [bary_split_path b hb (N - 1) K, hN1.2, hN1.1]
        have hfin : Nat.choose (N % b) (K % b) * bAryBinomialCoefficient b (N / b) (K / b) hb
          = Nat.choose (N % b - 1) (K % b - 1) * bAryBinomialCoefficient b (N / b) (K / b) hb
          + Nat.choose (N % b - 1) (K % b) * bAryBinomialCoefficient b (N / b) (K / b) hb := by
          generalize hA : N % b - 1 = A
          generalize hB : K % b - 1 = B
          have hNA : N % b = A + 1 := by omega
          have hKA : K % b = B + 1 := by omega
          rw [hNA, hKA, Nat.choose_succ_succ, add_mul]
        rwa [eNK, e1, e2]


/--
[bary_pascal_all](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.bary_pascal_all := @_root_.bary_pascal_all_path


/--
[bAryBinomialCoefficient_pascal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma bAryBinomialCoefficient_pascal_path
  {b n k : ℕ}
-- given
  (hb : 2 ≤ b)
  (hk : 0 < k)
  (hkn : k ≤ n)
  (hne : bAryBinomialCoefficient b n k hb ≠ 0) :
-- imply
  bAryBinomialCoefficient b n k hb =
    bAryBinomialCoefficient b (n - 1) (k - 1) hb + bAryBinomialCoefficient b (n - 1) k hb :=
-- proof
  bary_pascal_all_path b hb n k hkn hk (by omega) hne


/--
[bAryBinomialCoefficient_pascal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.bAryBinomialCoefficient_pascal := @_root_.bAryBinomialCoefficient_pascal_path


/--
[bary_prod_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma bary_prod_eq_path (b : ℕ) (hb : 2 ≤ b) (M J : ℕ) :
  ∏ i ∈ Finset.range (M + J + 1), Nat.choose ((M / b ^ i) % b) ((J / b ^ i) % b)
    = bAryBinomialCoefficient b M J hb :=
  (main b M J hb (lt_base_pow_path b hb M _ (by omega))
    (lt_base_pow_path b hb J _ (by omega))).symm


/--
[bary_prod_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
public abbrev MetaMathlibExt.bary_prod_eq := @_root_.bary_prod_eq_path


/--
[baryBinomial_symmetry_and_pascal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/BAryBinomialSymmetryPascal.lean)
-/
@[path]
private lemma baryBinomial_symmetry_and_pascal_path
  {b : ℕ}
  {n k : ℤ}
-- given
  (hb : 2 ≤ b)
  (hn : 0 < n)
  (hk : 0 ≤ k)
  (hkn : k ≤ n) :
-- imply
  let baryBinomial : ℤ → ℤ → ℕ := by
-- proof
  intro bb
  have hbb : bb = fun m j : ℤ =>
    if 0 ≤ m ∧ 0 ≤ j then
      let m' := m.toNat
      let j' := j.toNat
      ∏ i ∈ Finset.range (m' + j' + 1),
        Nat.choose ((m' / b ^ i) % b) ((j' / b ^ i) % b)
    else
      0 := rfl
  rw [hbb]
  simp only []
  obtain ⟨N, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg hn.le).symm⟩
  obtain ⟨K, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
  have hN : 0 < N := by omega
  have hKN : K ≤ N := by exact_mod_cast hkn
  have c1 : 0 ≤ (↑N : ℤ) ∧ 0 ≤ (↑K : ℤ) := by
    constructor <;> omega
  have c2 : 0 ≤ (↑N : ℤ) ∧ 0 ≤ (↑N : ℤ) - ↑K := ⟨by omega, sub_nonneg.mpr hkn⟩
  have hsub : ((↑N : ℤ) - ↑K).toNat = N - K := by
    rw [← Int.natCast_sub hKN, Int.toNat_natCast]
  refine ⟨?_, ?_⟩
  · rw [ite_eq_left c1, ite_eq_left c2]
    simp only [Int.toNat_natCast, hsub, bary_prod_eq_path b hb]
    exact bAryBinomialCoefficient_symm_path b N K hb hKN
  · intro hne
    rw [ite_eq_left c1] at hne ⊢
    simp only [Int.toNat_natCast, bary_prod_eq_path b hb] at hne ⊢
    by_cases hK0 : K = 0
    · subst hK0
      have cn1 : (0 : ℤ) ≤ ↑N - 1 := by
        have h1 : (1 : ℤ) ≤ ↑N := by omega
        omega
      have hneg : ¬ (0 : ℤ) ≤ ((0 : ℕ) : ℤ) - 1 := by decide
      rw [ite_eq_right (fun h => hneg h.2)]
      have cp : 0 ≤ (↑N : ℤ) - 1 ∧ 0 ≤ ((0 : ℕ) : ℤ) := ⟨cn1, by omega⟩
      rw [ite_eq_left cp]
      rw [bary_zero_right_path b hb, bary_zero_right_path b hb, zero_add]
    · have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
      have cn1 : (0 : ℤ) ≤ ↑N - 1 := by
        have h1 : (1 : ℤ) ≤ ↑N := by omega
        omega
      have ck1 : (0 : ℤ) ≤ ↑K - 1 := by
        have h1 : (1 : ℤ) ≤ ↑K := by omega
        omega
      have cp1 : 0 ≤ (↑N : ℤ) - 1 ∧ 0 ≤ (↑K : ℤ) - 1 := ⟨cn1, ck1⟩
      have cp2 : 0 ≤ (↑N : ℤ) - 1 ∧ 0 ≤ (↑K : ℤ) := ⟨cn1, by omega⟩
      rw [ite_eq_left cp1, ite_eq_left cp2]
      have hNm1 : ((↑N : ℤ) - 1).toNat = N - 1 := by
        have h1 : ((N - 1 : ℕ) : ℤ) = ↑N - 1 := by
          rw [Int.natCast_sub hN, Int.natCast_one]
        rw [← h1, Int.toNat_natCast]
      have hKm1 : ((↑K : ℤ) - 1).toNat = K - 1 := by
        have h1 : ((K - 1 : ℕ) : ℤ) = ↑K - 1 := by
          rw [Int.natCast_sub hKpos, Int.natCast_one]
        rw [← h1, Int.toNat_natCast]
      rw [hNm1, hKm1]
      exact bAryBinomialCoefficient_pascal_path b N K hb hKpos hKN hne


-- created on 2026-10-20
-- updated on 2026-12-30