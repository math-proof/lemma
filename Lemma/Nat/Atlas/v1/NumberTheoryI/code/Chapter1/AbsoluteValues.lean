module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.NumberTheoryI.code.Chapter1.AbsoluteValues.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped BigOperators


/--
[ostrowski_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma main
  {v : AbsoluteValue ℚ ℝ}
-- given
  (h_v : v.IsNontrivial) :
-- imply
  v.IsEquiv absAbsoluteValue ∨ (∃ p : ℕ, ∃ _ : Fact (Nat.Prime p), v.IsEquiv (padicAbsoluteValueReal p)) :=
-- proof
  match Rat.AbsoluteValue.equiv_real_or_padic v h_v with
  | Or.inl h => Or.inl h
  | Or.inr ⟨p, ⟨hp, h⟩, _⟩ => Or.inr ⟨p, hp, h⟩

/--
[padicNorm_eq_one_of_not_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma padicNorm_eq_one_of_not_dvd_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {x : ℚ}
-- given
  (h_num : ¬ p ∣ x.num.natAbs)
  (h_den : ¬ p ∣ x.den) :
-- imply
  padicNorm p x = 1 := by
-- proof
  rw [show (x : ℚ) = x.num / x.den from (Rat.num_div_den x).symm, padicNorm.div,
      (padicNorm.int_eq_one_iff _).mpr (fun h => h_num (Int.ofNat_dvd_left.mp h)),
      (padicNorm.nat_eq_one_iff _).mpr h_den, div_one]

/--
[finite_nat_primes_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma finite_nat_primes_dvd_path
  {N : ℕ}
-- given
  (h_N : N ≠ 0) :
-- imply
  {p : Nat.Primes | p.val ∣ N}.Finite :=
-- proof
  (((Finset.Icc 1 N : Finset ℕ).preimage (fun p : Nat.Primes => p.val)
    (fun a _ b _ h => Subtype.val_injective h)).finite_toSet).subset fun p hdvd => by
    change p.val ∣ N at hdvd
    exact Finset.mem_preimage.mpr (Finset.mem_Icc.mpr
      ⟨p.property.one_le, Nat.le_of_dvd (Nat.pos_of_ne_zero h_N) hdvd⟩)

/--
[PF_finsupp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma PF_finsupp_path
  {x : ℚ}
-- given
  (h_x : x ≠ 0) :
-- imply
  Set.Finite (Function.mulSupport fun p : Nat.Primes => (padicNorm p.val x : ℝ)) := by
-- proof
  refine (finite_nat_primes_dvd_path (N := x.num.natAbs * x.den) ?_).subset ?_
  ·
    intro heq
    rw [Nat.mul_eq_zero] at heq
    obtain h | h := heq
    · exact h_x (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp h))
    · exact absurd h x.den_pos.ne'
  ·
    intro p hmem
    by_contra hndvd
    apply Function.mem_mulSupport.mp hmem
    exact_mod_cast @padicNorm_eq_one_of_not_dvd_path p.val ⟨p.property⟩ x
      (fun h => hndvd (h.mul_right _)) (fun h => hndvd (h.mul_left _))

/--
[PF_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma PF_prime_path
  {q : ℕ}
-- given
  (h_q : Nat.Prime q) :
-- imply
  (|(↑(q : ℚ) : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val (q : ℚ)) : ℝ) = 1) := by
-- proof
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr h_q.pos
  have habs : |(↑(q : ℚ) : ℝ)| = (q : ℝ) := by
    rw [show ((q : ℚ) : ℝ) = (q : ℝ) by push_cast; ring]
    exact abs_of_pos hq_pos
  have hfin : ∀ a : Nat.Primes, a ≠ ⟨q, h_q⟩ → (↑(padicNorm a.val (q : ℚ)) : ℝ) = 1 := by
    intro a ha
    obtain ⟨p, hp⟩ := a
    simp only
    exact_mod_cast @padicNorm.padicNorm_of_prime_of_ne p q ⟨hp⟩ ⟨h_q⟩
      (fun h => ha (Subtype.ext h))
  rw [habs, finprod_eq_single _ ⟨q, h_q⟩ hfin]
  push_cast [padicNorm.padicNorm_p h_q.one_lt]
  exact mul_inv_cancel₀ hq_pos.ne'

/--
[PF_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma PF_mul_path
  {a b : ℚ}
-- given
  (h_fa : Set.Finite (Function.mulSupport fun p : Nat.Primes => (padicNorm p.val a : ℝ)))
  (h_fb : Set.Finite (Function.mulSupport fun p : Nat.Primes => (padicNorm p.val b : ℝ)))
  (h_a : |(a : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val a) : ℝ) = 1)
  (h_b : |(b : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val b) : ℝ) = 1) :
-- imply
  (|(↑(a * b) : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val (a * b)) : ℝ) = 1) := by
-- proof
  have hprod_eq : (fun p : Nat.Primes => (padicNorm p.val (a * b) : ℝ)) =
      (fun p : Nat.Primes => (padicNorm p.val a : ℝ) * (padicNorm p.val b : ℝ)) := by
    ext ⟨p, hp⟩
    simp only
    exact_mod_cast @padicNorm.mul p ⟨hp⟩ a b
  have habs : |(↑(a * b) : ℝ)| = |(a : ℝ)| * |(b : ℝ)| := by
    push_cast
    exact abs_mul _ _
  have hring : |(a : ℝ)| * |(b : ℝ)| * ((∏ᶠ p : Nat.Primes, (↑(padicNorm p.val a) : ℝ)) * (∏ᶠ p : Nat.Primes, (↑(padicNorm p.val b) : ℝ))) =
      (|(a : ℝ)| * ∏ᶠ p : Nat.Primes, (↑(padicNorm p.val a) : ℝ)) *
      (|(b : ℝ)| * ∏ᶠ p : Nat.Primes, (↑(padicNorm p.val b) : ℝ)) := by ring
  rw [habs, hprod_eq, finprod_mul_distrib h_fa h_fb, hring, h_a, h_b, mul_one]

/--
[PF_nat_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma PF_nat_pos_path
  {n : ℕ}
-- given
  (h_n : n > 0) :
-- imply
  (|(↑(n : ℚ) : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val (n : ℚ)) : ℝ) = 1) := by
-- proof
  induction n using Nat.strongRecOn with
  | _ n ih =>
    if hn1 : n = 1 then
      subst hn1
      simp
    else
      set q := n.minFac
      set m := n / q
      have hq_prime := Nat.minFac_prime (by omega)
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd h_n (Nat.minFac_dvd n)) hq_prime.pos
      have hm_lt : m < n := Nat.div_lt_self h_n hq_prime.one_lt
      have hn_cast : (n : ℚ) = (m : ℚ) * (q : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm
      rw [hn_cast]
      apply PF_mul_path
      · exact PF_finsupp_path (Nat.cast_ne_zero.mpr hm_pos.ne')
      · exact PF_finsupp_path (Nat.cast_ne_zero.mpr hq_prime.pos.ne')
      · exact ih m hm_lt hm_pos
      · exact PF_prime_path hq_prime

/--
[PF_int](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma PF_int_path
  {z : ℤ}
-- given
  (h_z : z ≠ 0) :
-- imply
  (|(↑(z : ℚ) : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val (z : ℚ)) : ℝ) = 1) := by
-- proof
  have hna : 0 < z.natAbs := Int.natAbs_pos.mpr h_z
  obtain hz_neg | hz_pos := Int.lt_or_lt_of_ne h_z
  ·
    have heq : (z : ℚ) = -((z.natAbs : ℕ) : ℚ) := by
      rw [← Int.cast_natCast z.natAbs, ← Int.cast_neg]
      congr 1
      omega
    have habs : |((-↑↑z.natAbs : ℚ) : ℝ)| = |(↑(↑z.natAbs : ℚ) : ℝ)| := by
      push_cast
      exact abs_neg _
    simp_rw [heq, padicNorm.neg, habs]
    exact PF_nat_pos_path hna
  ·
    have heq : (z : ℚ) = ((z.natAbs : ℕ) : ℚ) := by
      rw [← Int.cast_natCast z.natAbs]
      congr 1
      exact (Int.natAbs_of_nonneg hz_pos.le).symm
    rw [heq]
    exact PF_nat_pos_path hna

/--
[product_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma product_formula_path
  {x : ℚ}
-- given
  (h_x : x ≠ 0) :
-- imply
  (|(x : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val x) : ℝ) = 1) := by
-- proof
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := by
    rw [← Int.cast_natCast x.den]
    exact (Rat.num_div_den x).symm
  have habs : |(↑((x.num : ℚ) / (x.den : ℚ)) : ℝ)| =
      |(↑(x.num : ℚ) : ℝ)| / |(↑(x.den : ℚ) : ℝ)| := by
    push_cast
    exact abs_div _ _
  have hprod : (fun p : Nat.Primes => (padicNorm p.val ((x.num : ℚ) / (x.den : ℚ)) : ℝ)) =
      (fun p : Nat.Primes => (padicNorm p.val (x.num : ℚ) : ℝ) / (padicNorm p.val (x.den : ℚ) : ℝ)) := by
    ext ⟨p, hp⟩
    simp only
    exact_mod_cast @padicNorm.div p ⟨hp⟩ (x.num : ℚ) (x.den : ℚ)
  rw [hx_eq, habs, hprod, finprod_div_distrib
    (PF_finsupp_path (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr h_x)))
    (PF_finsupp_path (Nat.cast_ne_zero.mpr x.den_pos.ne')),
    div_mul_div_comm,
    PF_int_path (Rat.num_ne_zero.mpr h_x),
    PF_nat_pos_path x.den_pos,
    div_self one_ne_zero]

/--
[AbsoluteValue.pow_le_mul_max_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma pow_le_mul_max_pow_path
  [Field k]
  {v : AbsoluteValue k ℝ}
  {x y : k}
  {n : ℕ}
-- given
  (h_v : ∀ n : ℕ, v (↑n) ≤ 1) :
-- imply
  v (x + y) ^ n ≤ (↑n + 1) * max (v x) (v y) ^ n := by
-- proof
  rw [← v.map_pow]
  rw [add_pow x y n]
  rw [← Nat.Iio_eq_range]
  calc
    _ ≤ ∑ m < n + 1, v (x ^ m * y ^ (n - m) * ↑(n.choose m)) :=
      v.sum_le _ _
    _ ≤ ∑ _ < n + 1, max (v x) (v y) ^ n := by
      apply Finset.sum_le_sum
      intro m hm
      rw [Finset.mem_Iio] at hm
      have hmn : m + (n - m) = n := Nat.add_sub_cancel' (by omega)
      rw [map_mul, map_mul, map_pow, map_pow]
      have h1 : v x ^ m * v y ^ (n - m) * v (↑(n.choose m)) ≤ v x ^ m * v y ^ (n - m) * 1 :=
        mul_le_mul_of_nonneg_left (h_v _)
          (mul_nonneg (pow_nonneg (v.nonneg _) _) (pow_nonneg (v.nonneg _) _))
      have h2 : v x ^ m * v y ^ (n - m) * 1 = v x ^ m * v y ^ (n - m) := by ring
      have h3 : v x ^ m * v y ^ (n - m) ≤ max (v x) (v y) ^ m * max (v x) (v y) ^ (n - m) :=
        mul_le_mul
          (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _)
          (pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) _)
          (pow_nonneg (v.nonneg _) _)
          (pow_nonneg (le_max_of_le_left (v.nonneg _)) _)
      refine h1.trans (h2.trans_le (h3.trans_eq ?_))
      rw [← pow_add, hmn]
    _ = (↑n + 1) * max (v x) (v y) ^ n := by
      simp [Finset.sum_const]

/--
[AbsoluteValue.isNonarchimedean_iff_natCast_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma isNonarchimedean_iff_natCast_le_one_path
  [Field k]
  {v : AbsoluteValue k ℝ} :
-- imply
  IsNonarchimedean (v : k → ℝ) ↔ ∀ n : ℕ, n > 0 → v (n • (1 : k)) ≤ 1 := by
-- proof
  constructor
  ·
    intro hna n _
    rw [nsmul_eq_mul, mul_one]
    exact IsNonarchimedean.apply_natCast_le_one (by simp [v.map_zero]) v.map_one hna
  ·
    intro h x y
    have h' : ∀ n : ℕ, v (↑n) ≤ 1 := by
      intro n
      obtain rfl | hn := n.eq_zero_or_pos
      · simp [v.map_zero]
      ·
        specialize h n hn
        rwa [nsmul_eq_mul, mul_one] at h
    by_contra hlt
    push Not at hlt
    have hM_pos : 0 < max (v x) (v y) := by
      by_contra h
      push Not at h
      have hx : v x = 0 := le_antisymm ((le_max_left _ _).trans h) (v.nonneg x)
      have hy : v y = 0 := le_antisymm ((le_max_right _ _).trans h) (v.nonneg y)
      simp [v.eq_zero.mp hx, v.eq_zero.mp hy] at hlt
    set M := max (v x) (v y)
    set r := v (x + y) / M
    have hr_gt_one : 1 < r := (one_lt_div hM_pos).mpr hlt
    have hr_bound : ∀ n : ℕ, r ^ n ≤ ↑n + 1 := by
      intro n
      rw [div_pow, div_le_iff₀ (pow_pos hM_pos n)]
      exact pow_le_mul_max_pow_path h'
    obtain ⟨m, hm⟩ := Real.exists_natCast_add_one_lt_pow_of_one_lt hr_gt_one
    linarith [hr_bound m]

/--
[lemma_1_4_forward](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma lemma_1_4_forward_path
  [Field k]
  {v : AbsoluteValue k ℝ}
-- given
  (h_v : IsNonarchimedean v) :
-- imply
  ∀ n : ℕ, v (n : k) ≤ 1 :=
-- proof
  fun _ => h_v.apply_natCast_le_one (by simp [v.map_zero]) v.map_one

/--
[lemma_1_4](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma lemma_1_4_path
  [Field k]
  {v : AbsoluteValue k ℝ} :
-- imply
  IsNonarchimedean v ↔ ∀ n : ℕ, v (n : k) ≤ 1 :=
-- proof
  ⟨lemma_1_4_forward_path,
    fun hv => (isNonarchimedean_iff_natCast_le_one_path (v := v)).mpr
      (fun n _ => by rw [nsmul_eq_mul, mul_one]; exact hv n)⟩

/--
[corollary_1_5_part1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma corollary_1_5_part1_path
  [Field k]
  {p : ℕ} [CharP k p]
  {v : AbsoluteValue k ℝ}
-- given
  (h_p : p ≠ 0) :
-- imply
  IsNonarchimedean v := by
-- proof
  apply (lemma_1_4_path (v := v)).mpr
  intro n
  if h_dvd : p ∣ n then
    rw [show (n : k) = 0 from (CharP.cast_eq_zero_iff k p n).mpr h_dvd, map_zero]
    exact le_of_lt one_pos
  else
    have hn : (n : k) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff k p]
    have : NeZero p := ⟨h_p⟩
    have hp' : Fact (Nat.Prime p) := CharP.char_is_prime_of_pos k p
    have : ExpChar k p := ExpChar.prime hp'.out
    have hfrob : (n : k) ^ p = (n : k) := by
      rw [← frobenius_def]
      exact map_natCast (frobenius k p) n
    have hpow : (n : k) ^ (p - 1) = 1 := by
      have hp1 : 1 ≤ p := Nat.Prime.one_le hp'.out
      have : (n : k) ^ (p - 1) * (n : k) = 1 * (n : k) := by
        rwa [one_mul, ← pow_succ, Nat.sub_add_cancel hp1]
      exact mul_right_cancel₀ hn this
    have hvpow : v (n : k) ^ (p - 1) = 1 := by
      rw [← map_pow, hpow, map_one]
    refine le_of_eq ((pow_eq_one_iff_of_nonneg (v.nonneg _) ?_).mp hvpow)
    have := Nat.Prime.two_le hp'.out
    omega

/--
[corollary_1_5_part2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma corollary_1_5_part2_path
  [Field k]
  [Fintype k]
  {v : AbsoluteValue k ℝ} :
-- imply
  ∀ x : k, x ≠ 0 → v x = 1 := by
-- proof
  intro x hx
  have hpow : x ^ (Fintype.card k - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
  have hvpow : v x ^ (Fintype.card k - 1) = 1 := by
    rw [← map_pow, hpow, map_one]
  refine (pow_eq_one_iff_of_nonneg (v.nonneg _) ?_).mp hvpow
  have := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial k)
  omega

/--
[absValue_charP_isNonarchimedean_and_finite_trivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
@[path]
private lemma absValue_charP_isNonarchimedean_and_finite_trivial_path
  [Field k]
  {p : ℕ} [CharP k p]
  {v : AbsoluteValue k ℝ}
-- given
  (h_p : p ≠ 0) :
-- imply
  IsNonarchimedean v ∧ (∀ [Fintype k], ∀ x : k, x ≠ 0 → v x = 1) :=
-- proof
  ⟨corollary_1_5_part1_path h_p, fun {_} x hx => corollary_1_5_part2_path x hx⟩

/--
[ostrowski_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev ostrowski_theorem
  {v : AbsoluteValue ℚ ℝ}
-- given
  (hv : v.IsNontrivial) :
-- imply
  v.IsEquiv absAbsoluteValue ∨ (∃ p : ℕ, ∃ _ : Fact (Nat.Prime p), v.IsEquiv (padicAbsoluteValueReal p)) :=
-- proof
  main hv

/--
[padicNorm_eq_one_of_not_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev padicNorm_eq_one_of_not_dvd
  {x : ℚ}
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
-- given
  (hnum : ¬ p ∣ x.num.natAbs)
  (hden : ¬ p ∣ x.den) :
-- imply
  padicNorm p x = 1 :=
-- proof
  padicNorm_eq_one_of_not_dvd_path hnum hden

/--
[finite_nat_primes_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev finite_nat_primes_dvd
  {N : ℕ}
-- given
  (hN : N ≠ 0) :
-- imply
  {p : Nat.Primes | p.val ∣ N}.Finite :=
-- proof
  finite_nat_primes_dvd_path hN

/--
[PF_finsupp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev PF_finsupp
  {x : ℚ}
-- given
  (hx : x ≠ 0) :
-- imply
  Set.Finite (Function.mulSupport fun p : Nat.Primes => (padicNorm p.val x : ℝ)) :=
-- proof
  PF_finsupp_path hx

/--
[PF_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev PF_prime
  {q : ℕ}
-- given
  (hq : Nat.Prime q) :
-- imply
  (|(↑(q : ℚ) : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val (q : ℚ)) : ℝ) = 1) :=
-- proof
  PF_prime_path hq

/--
[PF_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev PF_mul
  {a b : ℚ}
-- given
  (hfa : Set.Finite (Function.mulSupport fun p : Nat.Primes => (padicNorm p.val a : ℝ)))
  (hfb : Set.Finite (Function.mulSupport fun p : Nat.Primes => (padicNorm p.val b : ℝ)))
  (ha1 : |(a : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val a) : ℝ) = 1)
  (hb1 : |(b : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val b) : ℝ) = 1) :
-- imply
  (|(↑(a * b) : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val (a * b)) : ℝ) = 1) :=
-- proof
  PF_mul_path hfa hfb ha1 hb1

/--
[PF_nat_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev PF_nat_pos
  {n : ℕ}
-- given
  (hn : 0 < n) :
-- imply
  (|(↑(n : ℚ) : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val (n : ℚ)) : ℝ) = 1) :=
-- proof
  PF_nat_pos_path hn

/--
[PF_int](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev PF_int
  {z : ℤ}
-- given
  (hz : z ≠ 0) :
-- imply
  (|(↑(z : ℚ) : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val (z : ℚ)) : ℝ) = 1) :=
-- proof
  PF_int_path hz

/--
[product_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev product_formula
  {x : ℚ}
-- given
  (hx : x ≠ 0) :
-- imply
  (|(x : ℝ)| * ∏ᶠ (p : Nat.Primes), (↑(padicNorm p.val x) : ℝ) = 1) :=
-- proof
  product_formula_path hx

/--
[AbsoluteValue.pow_le_mul_max_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev AbsoluteValue.pow_le_mul_max_pow
  [Field k]
  {v : AbsoluteValue k ℝ}
  {x y : k}
  {n : ℕ}
-- given
  (hv : ∀ n : ℕ, v (↑n) ≤ 1) :
-- imply
  v (x + y) ^ n ≤ (↑n + 1) * max (v x) (v y) ^ n :=
-- proof
  pow_le_mul_max_pow_path hv

/--
[AbsoluteValue.isNonarchimedean_iff_natCast_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev AbsoluteValue.isNonarchimedean_iff_natCast_le_one
  [Field k]
  {v : AbsoluteValue k ℝ} :
-- imply
  IsNonarchimedean (v : k → ℝ) ↔ ∀ n : ℕ, 0 < n → v (n • (1 : k)) ≤ 1 :=
-- proof
  isNonarchimedean_iff_natCast_le_one_path

/--
[lemma_1_4_forward](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev lemma_1_4_forward
  [Field k]
  {v : AbsoluteValue k ℝ}
-- given
  (hv : IsNonarchimedean v) :
-- imply
  ∀ n : ℕ, v (n : k) ≤ 1 :=
-- proof
  lemma_1_4_forward_path hv

/--
[lemma_1_4](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev lemma_1_4
  [Field k]
  {v : AbsoluteValue k ℝ} :
-- imply
  IsNonarchimedean v ↔ ∀ n : ℕ, v (n : k) ≤ 1 :=
-- proof
  lemma_1_4_path

/--
[corollary_1_5_part1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev corollary_1_5_part1
  [Field k]
  {p : ℕ} [CharP k p]
  {v : AbsoluteValue k ℝ}
-- given
  (hp : p ≠ 0) :
-- imply
  IsNonarchimedean v :=
-- proof
  corollary_1_5_part1_path hp

/--
[corollary_1_5_part2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev corollary_1_5_part2
  [Field k]
  [Fintype k]
  {v : AbsoluteValue k ℝ} :
-- imply
  ∀ x : k, x ≠ 0 → v x = 1 :=
-- proof
  corollary_1_5_part2_path

/--
[absValue_charP_isNonarchimedean_and_finite_trivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/AbsoluteValues.lean)
-/
public abbrev absValue_charP_isNonarchimedean_and_finite_trivial
  [Field k]
  {v : AbsoluteValue k ℝ}
  {p : ℕ} [CharP k p]
-- given
  (hp : p ≠ 0) :
-- imply
  IsNonarchimedean v ∧ (∀ [Fintype k], ∀ x : k, x ≠ 0 → v x = 1) :=
-- proof
  absValue_charP_isNonarchimedean_and_finite_trivial_path hp


-- created on 2026-10-23
-- updated on 2026-12-19
