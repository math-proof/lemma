module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.ECDLP.Part4
open Finset Real Filter Asymptotics MeasureTheory
open Complex
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[prime_101](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma main
-- imply
  Nat.Prime 101 := by
-- proof
decide


/--
[prime_101](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev prime_101 := @_root_.main

/--
[ex_9_1_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma ex_9_1_pow_path
-- imply
  (3 : ZMod 101) ^ 24 = 37 := by
-- proof
decide


/--
[ex_9_1_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev ex_9_1_pow := @_root_.ex_9_1_pow_path

/--
[card_units_101](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma card_units_101_path
-- imply
  Fintype.card (ZMod 101)ˣ = 100 := by
-- proof
  rw [ZMod.card_units_eq_totient]
  decide


/--
[card_units_101](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev card_units_101 := @_root_.card_units_101_path

/--
[order_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma order_factorization_path
-- imply
  (100 : ℕ) = 2 ^ 2 * 5 ^ 2 := by
-- proof
norm_num
section Example_9_2


/--
[order_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev order_factorization := @_root_.order_factorization_path

/--
[ex_9_2_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma ex_9_2_mul_path
-- imply
  (46 : ZMod 101) * 3 = 37 := by
-- proof
decide


/--
[ex_9_2_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev ex_9_2_mul := @_root_.ex_9_2_mul_path

/--
[card_ZMod_101](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma card_ZMod_101_path
-- imply
  Fintype.card (ZMod 101) = 101 :=
-- proof
  ZMod.card 101


/--
[card_ZMod_101](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev card_ZMod_101 := @_root_.card_ZMod_101_path

/--
[prime_order_101](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma prime_order_101_path
-- imply
  Nat.Prime 101 := by
-- proof
decide


/--
[prime_order_101](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev prime_order_101 := @_root_.prime_order_101_path

/--
[inv_3_mod_101](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma inv_3_mod_101_path
-- imply
  (3 : ZMod 101)⁻¹ = 34 := by
-- proof
decide


/--
[inv_3_mod_101](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev inv_3_mod_101 := @_root_.inv_3_mod_101_path

/--
[ex_9_2_via_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma ex_9_2_via_inv_path
-- imply
  (34 : ZMod 101) * 37 = 46 := by
-- proof
decide
end Example_9_2
open Finset Real Filter Asymptotics MeasureTheory
section Theorem_9_3


/--
[ex_9_2_via_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev ex_9_2_via_inv := @_root_.ex_9_2_via_inv_path

/--
[birthdayProb_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma birthdayProb_zero_path
  {N : ℕ} :
-- imply
  birthdayProb N 0 = 1 := by
-- proof
  simp [birthdayProb]


/--
[birthdayProb_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev birthdayProb_zero := @_root_.birthdayProb_zero_path

/--
[birthdayProb_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma birthdayProb_succ_path
  {N : ℕ}
  {n : ℕ} :
-- imply
  birthdayProb N (n + 1) = birthdayProb N n * (1 - (↑(n + 1) : ℝ) / ↑N) := by
-- proof
  simp [birthdayProb, Finset.prod_range_succ]


/--
[birthdayProb_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev birthdayProb_succ := @_root_.birthdayProb_succ_path

/--
[factor_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma factor_pos_path
  {N : ℕ}
  {i : ℕ}
-- given
  (hN : 0 < N)
  (hi : i + 1 < N) :
-- imply
  (0 : ℝ) < 1 - (↑(i + 1) : ℝ) / ↑N := by
-- proof
  rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hN)]; exact_mod_cast hi


/--
[factor_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev factor_pos := @_root_.factor_pos_path

/--
[birthdayProb_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma birthdayProb_pos_path
  {N : ℕ}
  {n : ℕ}
-- given
  (hN : 0 < N)
  (hn : n < N) :
-- imply
  0 < birthdayProb N n := by
-- proof
  unfold birthdayProb; apply Finset.prod_pos
  intro i hi; rw [Finset.mem_range] at hi; exact factor_pos_path hN (by omega)


/--
[birthdayProb_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev birthdayProb_pos := @_root_.birthdayProb_pos_path

/--
[birthdayProb_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma birthdayProb_le_one_path
  {N : ℕ}
  {n : ℕ}
-- given
  (hN : 0 < N)
  (hn : n < N) :
-- imply
  birthdayProb N n ≤ 1 := by
-- proof
  unfold birthdayProb; apply Finset.prod_le_one
  · intro i hi; rw [Finset.mem_range] at hi; exact le_of_lt (factor_pos_path hN (by omega))
  · intro i hi; rw [Finset.mem_range] at hi
    linarith [show (0 : ℝ) ≤ (↑(i + 1) : ℝ) / ↑N from by positivity]


/--
[birthdayProb_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev birthdayProb_le_one := @_root_.birthdayProb_le_one_path

/--
[log_factor_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma log_factor_le_path
  {N : ℕ}
  {i : ℕ}
-- given
  (hN : 0 < N)
  (hi : i + 1 < N) :
-- imply
  Real.log (1 - (↑(i + 1) : ℝ) / ↑N) ≤ -(↑(i + 1) : ℝ) / ↑N := by
-- proof
  have h1 : 0 < 1 - (↑(i + 1) : ℝ) / ↑N := factor_pos_path hN hi
  have h2 := Real.log_le_sub_one_of_pos h1
  linarith [show 1 - (↑(i + 1) : ℝ) / ↑N - 1 = -(↑(i + 1) : ℝ) / ↑N from by ring]


/--
[log_factor_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev log_factor_le := @_root_.log_factor_le_path

/--
[sum_range_succ_cast](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma sum_range_succ_cast_path
  {n : ℕ} :
-- imply
  ∑ i ∈ Finset.range n, (↑(i + 1) : ℝ) = ↑n * (↑n + 1) / 2 := by
-- proof
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring


/--
[sum_range_succ_cast](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev sum_range_succ_cast := @_root_.sum_range_succ_cast_path

/--
[birthdayProb_le_exp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma birthdayProb_le_exp_path
  {N : ℕ}
  {n : ℕ}
-- given
  (hN : 0 < N)
  (hn : n < N) :
-- imply
  birthdayProb N n ≤ Real.exp (-(↑n * (↑n + 1) / (2 * ↑N))) := by
-- proof
  rw [← Real.log_le_iff_le_exp (birthdayProb_pos_path hN hn)]
  unfold birthdayProb
  rw [Real.log_prod (fun i hi => by
    rw [Finset.mem_range] at hi; exact ne_of_gt (factor_pos_path hN (by omega)))]
  calc ∑ i ∈ Finset.range n, Real.log (1 - (↑(i + 1) : ℝ) / ↑N)
    ≤ ∑ i ∈ Finset.range n, (-(↑(i + 1) : ℝ) / ↑N) := by
      apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_range] at hi
      exact log_factor_le_path hN (by omega)
    _ = -(↑n * (↑n + 1) / (2 * ↑N)) := by
      simp_rw [show ∀ i : ℕ, -(↑(i + 1) : ℝ) / (↑N : ℝ) = -(↑(i + 1) : ℝ) * ((↑N : ℝ)⁻¹)
        from fun i => by ring]
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, sum_range_succ_cast_path]; ring


/--
[birthdayProb_le_exp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev birthdayProb_le_exp := @_root_.birthdayProb_le_exp_path

/--
[birthdayProb_le_exp_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma birthdayProb_le_exp_sq_path
  {N : ℕ}
  {n : ℕ}
-- given
  (hN : 0 < N)
  (hn : n < N) :
-- imply
  birthdayProb N n ≤ Real.exp (-((↑n : ℝ) ^ 2 / (2 * ↑N))) :=
-- proof
  calc birthdayProb N n
    ≤ Real.exp (-(↑n * (↑n + 1) / (2 * ↑N))) := birthdayProb_le_exp_path hN hn
    _ ≤ Real.exp (-((↑n : ℝ) ^ 2 / (2 * ↑N))) := by
      apply Real.exp_le_exp_of_le; apply neg_le_neg
      apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) < 2 * ↑N).le
      nlinarith [sq_nonneg (n : ℝ)]


/--
[birthdayProb_le_exp_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev birthdayProb_le_exp_sq := @_root_.birthdayProb_le_exp_sq_path

/--
[gaussian_integral_half_line](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma gaussian_integral_half_line_path
  {N : ℝ}
-- given
  (hN : 0 < N) :
-- imply
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / (2 * N)) * x ^ 2) = √(π * N / 2) := by
-- proof
  rw [integral_gaussian_Ioi]
  conv_lhs =>
    rw [show π / (1 / (2 * N)) = 4 * (π * N / 2) from by field_simp; ring]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 from by
      rw [show (4 : ℝ) = 2 ^ 2 from by norm_num]; exact Real.sqrt_sq (by norm_num)]
  ring


/--
[gaussian_integral_half_line](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev gaussian_integral_half_line := @_root_.gaussian_integral_half_line_path

/--
[gaussian_sum_asymptotic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma gaussian_sum_asymptotic_path
-- imply
  (fun N : ℕ => ∑ n ∈ Finset.range N, Real.exp (-((↑n : ℝ) ^ 2 / (2 * ↑N)))) ~[atTop] (fun N : ℕ => √(π * ↑N / 2)) := by
-- proof
  set S : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N,
    Real.exp (-((↑n : ℝ) ^ 2 / (2 * ↑N)))
  set V : ℕ → ℝ := fun N => √(π * ↑N / 2)
  show (S - V) =o[atTop] V
  have hO : (S - V) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    apply IsBigO.of_bound 2
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn => hn⟩] with N hN
    simp only [Pi.sub_apply, Real.norm_eq_abs, norm_one, mul_one]
    have hN' : (0 : ℕ) < N := by omega
    have hanti : AntitoneOn (fun x : ℝ => Real.exp (-(x ^ 2 / (2 * ↑N))))
      (Set.Icc 0 ↑N) := by
      intro a ha b hb hab
      apply Real.exp_le_exp_of_le; apply neg_le_neg
      apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) < 2 * ↑N).le
      exact sq_le_sq' (by linarith [ha.1, hb.2]) hab
    have hLB : ∫ x in (0 : ℝ)..(↑N : ℝ), Real.exp (-(x ^ 2 / (2 * ↑N))) ≤ S N := by
      have h := AntitoneOn.integral_le_sum (x₀ := 0) (a := N)
        (f := fun x => Real.exp (-(x ^ 2 / (2 * ↑N)))) (by simp [hanti])
      simp only [zero_add] at h; exact h
    have hShift : S N ≤ 1 + ∑ i ∈ Finset.range N,
      Real.exp (-(↑(i + 1) ^ 2 / (2 * ↑N))) := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      show ∑ n ∈ Finset.range (M + 1), _ ≤ _
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_div, neg_zero, Real.exp_zero]
      linarith [Finset.sum_le_sum_of_subset_of_nonneg
        (s := Finset.range M) (t := Finset.range (M + 1))
        (f := fun i => Real.exp (-(↑(i + 1) ^ 2 / (2 * ↑(M + 1)))))
        (Finset.range_mono (Nat.le_succ M))
        (fun i _ _ => Real.exp_nonneg _)]
    have hRS : ∑ i ∈ Finset.range N, Real.exp (-(↑(i + 1) ^ 2 / (2 * ↑N))) ≤
      ∫ x in (0 : ℝ)..(↑N : ℝ), Real.exp (-(x ^ 2 / (2 * ↑N))) := by
      have h := AntitoneOn.sum_le_integral (x₀ := 0) (a := N)
        (f := fun x => Real.exp (-(x ^ 2 / (2 * ↑N)))) (by simp [hanti])
      simp only [zero_add] at h; exact h
    have hGauss : V N = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / (2 * ↑N))) := by
      simp_rw [show ∀ x : ℝ, -(x ^ 2 / (2 * ↑N)) = -(1 / (2 * ↑N)) * x ^ 2
        from fun x => by ring]
      rw [integral_gaussian_Ioi]
      rw [show π / (1 / (2 * (↑N : ℝ))) = 4 * (π * ↑N / 2) from by field_simp; ring,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
        show √(4 : ℝ) = 2 from by
          rw [show (4:ℝ) = 2^2 from by norm_num]; exact Real.sqrt_sq (by norm_num)]
      ring
    have hIntUB : ∫ x in (0 : ℝ)..(↑N : ℝ), Real.exp (-(x ^ 2 / (2 * ↑N))) ≤ V N := by
      rw [hGauss, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ ↑N)]
      apply MeasureTheory.setIntegral_mono_set
      · have hb : (0 : ℝ) < 1 / (2 * ↑N) := by positivity
        exact (integrable_exp_neg_mul_sq hb).integrableOn.congr
          (Filter.Eventually.of_forall (fun x => by ring_nf))
      · exact Filter.Eventually.of_forall (fun x => Real.exp_nonneg _)
      · exact Filter.Eventually.of_forall (fun x hx => hx.1)
    have hIntLB : V N - 2 ≤
      ∫ x in (0 : ℝ)..(↑N : ℝ), Real.exp (-(x ^ 2 / (2 * ↑N))) := by
      have hdecomp : Set.Ioi (0 : ℝ) = Set.Ioc 0 ↑N ∪ Set.Ioi ↑N := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
        · intro hx; rcases le_or_gt x ↑N with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr h
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · linarith
      have hb : (0 : ℝ) < 1 / (2 * ↑N) := by positivity
      have hfI : IntegrableOn (fun x => Real.exp (-(x ^ 2 / (2 * ↑N)))) (Set.Ioi 0) :=
        (integrable_exp_neg_mul_sq hb).integrableOn.congr
          (ae_of_all _ (fun x => by ring_nf))
      have hSplit : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / (2 * ↑N)))) =
        (∫ x in Set.Ioc (0 : ℝ) ↑N, Real.exp (-(x ^ 2 / (2 * ↑N)))) +
        (∫ x in Set.Ioi ↑N, Real.exp (-(x ^ 2 / (2 * ↑N)))) := by
        conv_lhs => rw [hdecomp]
        exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hfI.mono_set (hdecomp ▸ Set.subset_union_left))
          (hfI.mono_set (hdecomp ▸ Set.subset_union_right))
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ ↑N), hGauss]
      have h2N : (0 : ℝ) < 2 * ↑N := by positivity
      have htail : ∫ x in Set.Ioi (↑N : ℝ), Real.exp (-(x ^ 2 / (2 * ↑N))) ≤ 2 :=
        calc ∫ x in Set.Ioi (↑N : ℝ), Real.exp (-(x ^ 2 / (2 * ↑N)))
          ≤ ∫ x in Set.Ioi (↑N : ℝ), Real.exp (-(1/2) * x) := by
            apply setIntegral_mono_on
            · exact hfI.mono_set (Set.Ioi_subset_Ioi (show (0 : ℝ) ≤ ↑N by positivity))
            · exact (exp_neg_integrableOn_Ioi ↑N (by norm_num : (0:ℝ) < 1/2)).congr
              (ae_of_all _ (fun x => by ring_nf))
            · exact measurableSet_Ioi
            · intro x hx
              apply Real.exp_le_exp_of_le
              by_contra h
              push Not at h
              have h1 : x ^ 2 / (2 * ↑N) < 1 / 2 * x := by linarith
              have h2 : x ^ 2 < x * ↑N := by
                have := (div_lt_iff₀ h2N).mp h1; nlinarith
              nlinarith [sq_nonneg (x - ↑N), Set.mem_Ioi.mp hx]
          _ = 2 * Real.exp (-(↑N / 2)) := by
            convert integral_exp_mul_Ioi (show -(1:ℝ)/2 < 0 by norm_num) ↑N using 1
            · congr 1; ext x; ring
            · ring
          _ ≤ 2 := by
            have : Real.exp (-(↑N / 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            linarith [mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) this]
      linarith [hSplit]
    rw [abs_le]; constructor
    · linarith [hLB, hIntLB]
    · linarith [hShift, hRS, hIntUB]
  have ho : (fun _ : ℕ => (1 : ℝ)) =o[atTop] V := by
    rw [isLittleO_one_left_iff ℝ]
    apply Filter.Tendsto.comp tendsto_norm_atTop_atTop
    exact tendsto_sqrt_atTop.comp (by
      apply Filter.Tendsto.atTop_div_const (by positivity : (0 : ℝ) < 2)
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
        (by positivity : (0 : ℝ) < π))
  exact hO.trans_isLittleO ho


/--
[gaussian_sum_asymptotic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev gaussian_sum_asymptotic := @_root_.gaussian_sum_asymptotic_path

/--
[expectedRho_le_gaussianSum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma expectedRho_le_gaussianSum_path
  {N : ℕ}
-- given
  (hN : 0 < N) :
-- imply
  expectedRho N ≤ ∑ n ∈ Finset.range N, Real.exp (-((↑n : ℝ) ^ 2 / (2 * ↑N))) :=
-- proof
  Finset.sum_le_sum fun n hn => birthdayProb_le_exp_sq_path hN (Finset.mem_range.mp hn)


/--
[expectedRho_le_gaussianSum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev expectedRho_le_gaussianSum := @_root_.expectedRho_le_gaussianSum_path

/--
[log_one_sub_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma log_one_sub_ge_path
  {x : ℝ}
-- given
  (hx0 : 0 ≤ x)
  (hx1 : x < 1) :
-- imply
  -x - x^2 / (1-x) ≤ Real.log (1 - x) := by
-- proof
  obtain rfl | hx0' := eq_or_lt_of_le hx0
  · simp
  have h := Real.abs_log_sub_add_sum_range_le (abs_lt.mpr ⟨by linarith, hx1⟩) 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, pow_succ] at h
  rw [abs_of_nonneg hx0'.le] at h; rw [abs_le] at h
  have h1 := h.1; simp only [pow_zero, one_mul, div_one] at h1
  rw [show x ^ 2 / (1 - x) = x * x / (1 - x) from by ring]; linarith


/--
[log_one_sub_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev log_one_sub_ge := @_root_.log_one_sub_ge_path

/--
[log_one_sub_ge'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma log_one_sub_ge'_path
  {x : ℝ}
-- given
  (hx0 : 0 ≤ x)
  (hx1 : x ≤ 1/2) :
-- imply
  -x - 2*x^2 ≤ Real.log (1 - x) := by
-- proof
  have h1x : 0 < 1 - x := by linarith
  calc -x - 2*x^2 ≤ -x - x^2/(1-x) := by
    apply sub_le_sub_left; rw [div_le_iff₀ h1x]; nlinarith [sq_nonneg x]
    _ ≤ Real.log (1-x) := log_one_sub_ge_path hx0 (by linarith)
/-- The expected rho-length `expectedRho N` is asymptotically equivalent to the
Gaussian sum `∑_{n<N} exp(-n²/(2N))` (via matching upper and lower bounds on each `birthdayProb`). -/
end Theorem_9_3
section Algorithm_9_5
variable {G : Type*} [AddCommGroup G]
variable {N : ℕ} [NeZero N]


/--
[log_one_sub_ge'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev log_one_sub_ge' := @_root_.log_one_sub_ge'_path

/--
[pollardRhoStep_preserves_invariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma pollardRhoStep_preserves_invariant_path
  [AddCommGroup G]
  {N : ℕ}
  [NeZero N]
  [Module (ZMod N) G]
  {cfg : PollardRhoConfig G N}
  {t : PollardRhoTriple N G}
-- given
  (hpart : cfg.PartitionValid)
  (hinv : t.IsValid cfg) :
-- imply
  (pollardRhoStep cfg t).IsValid cfg := by
-- proof
  simp only [pollardRhoStep, PollardRhoTriple.IsValid] at *
  rw [add_smul, add_smul, hpart (cfg.h t.γ), ← hinv]; abel


/--
[pollardRhoStep_preserves_invariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev pollardRhoStep_preserves_invariant := @_root_.pollardRhoStep_preserves_invariant_path

/--
[pollardRho_collision_relation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma pollardRho_collision_relation_path
  [AddCommGroup G]
  {N : ℕ}
  [NeZero N]
  [Module (ZMod N) G]
  {cfg : PollardRhoConfig G N}
  {t₁ t₂ : PollardRhoTriple N G}
-- given
  (h₁ : t₁.IsValid cfg)
  (h₂ : t₂.IsValid cfg)
  (hcoll : t₁.γ = t₂.γ) :
-- imply
  (t₁.a - t₂.a) • cfg.α = (t₂.b - t₁.b) • cfg.β := by
-- proof
  simp only [PollardRhoTriple.IsValid] at h₁ h₂
  rw [sub_smul, sub_smul]
  have key : t₁.a • cfg.α + t₁.b • cfg.β - (t₂.a • cfg.α + t₁.b • cfg.β) =
    t₂.a • cfg.α + t₂.b • cfg.β - (t₂.a • cfg.α + t₁.b • cfg.β) := by
    rw [h₁, h₂, hcoll]
  have lhs : t₁.a • cfg.α + t₁.b • cfg.β - (t₂.a • cfg.α + t₁.b • cfg.β) =
    t₁.a • cfg.α - t₂.a • cfg.α := by abel
  have rhs : t₂.a • cfg.α + t₂.b • cfg.β - (t₂.a • cfg.α + t₁.b • cfg.β) =
    t₂.b • cfg.β - t₁.b • cfg.β := by abel
  rwa [lhs, rhs] at key


/--
[pollardRho_collision_relation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev pollardRho_collision_relation := @_root_.pollardRho_collision_relation_path

/--
[pollardRho_dlog_extraction](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma pollardRho_dlog_extraction_path
  [AddCommGroup G]
  {N : ℕ}
  [NeZero N]
  [Module (ZMod N) G]
  {cfg : PollardRhoConfig G N}
  {t₁ t₂ : PollardRhoTriple N G}
-- given
  (h₁ : t₁.IsValid cfg)
  (h₂ : t₂.IsValid cfg)
  (hcoll : t₁.γ = t₂.γ)
  (hinv : IsUnit (t₂.b - t₁.b)) :
-- imply
  cfg.β = ((t₂.b - t₁.b)⁻¹ * (t₁.a - t₂.a)) • cfg.α := by
-- proof
  have key := pollardRho_collision_relation_path cfg t₁ t₂ h₁ h₂ hcoll
  have step := congr_arg ((t₂.b - t₁.b)⁻¹ • ·) key
  simp only [← mul_smul] at step
  rwa [ZMod.inv_mul_of_unit _ hinv, one_smul] at step


/--
[pollardRho_dlog_extraction](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev pollardRho_dlog_extraction := @_root_.pollardRho_dlog_extraction_path

/--
[pollardRhoIter_preserves_invariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma pollardRhoIter_preserves_invariant_path
  [AddCommGroup G]
  {N : ℕ}
  [NeZero N]
  [Module (ZMod N) G]
  {cfg : PollardRhoConfig G N}
  {t₀ : PollardRhoTriple N G}
  {n : ℕ}
-- given
  (hpart : cfg.PartitionValid)
  (h₀ : t₀.IsValid cfg) :
-- imply
  (pollardRhoIter cfg t₀ n).IsValid cfg := by
-- proof
  induction n with
  | zero => exact h₀
  | succ n ih => exact pollardRhoStep_preserves_invariant_path cfg _ hpart ih


/--
[pollardRhoIter_preserves_invariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev pollardRhoIter_preserves_invariant := @_root_.pollardRhoIter_preserves_invariant_path

/--
[pollardRhoIter_gamma_independent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma pollardRhoIter_gamma_independent_path
  [AddCommGroup G]
  {N : ℕ}
  [NeZero N]
  [Module (ZMod N) G]
  {cfg : PollardRhoConfig G N}
  {t₁ t₂ : PollardRhoTriple N G}
  {n : ℕ}
-- given
  (hγ : t₁.γ = t₂.γ) :
-- imply
  (pollardRhoIter cfg t₁ n).γ = (pollardRhoIter cfg t₂ n).γ := by
-- proof
  induction n with
  | zero => exact hγ
  | succ n ih =>
    simp only [pollardRhoIter, pollardRhoStep]
    rw [ih]
end Algorithm_9_5
section Theorem_9_7_Shoup
variable {p : ℕ} [hp : Fact (Nat.Prime p)]


/--
[pollardRhoIter_gamma_independent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev pollardRhoIter_gamma_independent := @_root_.pollardRhoIter_gamma_independent_path

/--
[card_roots_affine_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma card_roots_affine_le_one_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {ab : ZMod p × ZMod p}
-- given
  (hab : ab ≠ (0, 0)) :
-- imply
  (Finset.univ.filter (fun t : ZMod p => evalAffine ab t = 0)).card ≤ 1 := by
-- proof
  classical
  obtain ⟨a, b⟩ := ab
  simp only [evalAffine] at *
  by_cases ha : a = 0
  ·
    have hb : b ≠ 0 := by intro hb; exact hab (Prod.ext ha hb)
    have : ∀ t : ZMod p, ¬(0 * t + b = 0) := by intro t; simp [hb]
    simp only [ha, this, Finset.filter_false]; simp
  ·
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    rw [Finset.mem_filter] at ht₁ ht₂
    obtain ⟨_, h1⟩ := ht₁; obtain ⟨_, h2⟩ := ht₂
    have h1' : a * t₁ = -b := by rwa [add_eq_zero_iff_eq_neg] at h1
    have h2' : a * t₂ = -b := by rwa [add_eq_zero_iff_eq_neg] at h2
    exact mul_left_cancel₀ ha (h1'.trans h2'.symm)


/--
[card_roots_affine_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev card_roots_affine_le_one := @_root_.card_roots_affine_le_one_path

/--
[card_collision_pair_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma card_collision_pair_le_one_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {f g : ZMod p × ZMod p}
-- given
  (hfg : f ≠ g) :
-- imply
  (Finset.univ.filter (fun t : ZMod p => evalAffine f t = evalAffine g t)).card ≤ 1 := by
-- proof
  have heq : ∀ t : ZMod p, (evalAffine f t = evalAffine g t) ↔
    evalAffine (f.1 - g.1, f.2 - g.2) t = 0 := by
    intro t; simp only [evalAffine]
    constructor
    · intro h; have := sub_eq_zero.mpr h; linear_combination this
    · intro h
      have : f.1 * t + f.2 - (g.1 * t + g.2) = 0 := by linear_combination h
      exact sub_eq_zero.mp this
  simp_rw [heq]
  apply card_roots_affine_le_one_path
  intro h; apply hfg
  exact Prod.ext (sub_eq_zero.mp (congr_arg Prod.fst h)) (sub_eq_zero.mp (congr_arg Prod.snd h))


/--
[card_collision_pair_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev card_collision_pair_le_one := @_root_.card_collision_pair_le_one_path

/--
[card_lt_pairs_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma card_lt_pairs_eq_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {s : ℕ} :
-- imply
  (Finset.univ.filter (fun ij : Fin s × Fin s => ij.1 < ij.2)).card = s * (s - 1) / 2 := by
-- proof
  suffices h : 2 * (Finset.univ.filter (fun ij : Fin s × Fin s => ij.1 < ij.2)).card =
    s * (s - 1) by omega
  have h_sym : (Finset.univ.filter (fun ij : Fin s × Fin s => ij.1 < ij.2)).card =
    (Finset.univ.filter (fun ij : Fin s × Fin s => ij.2 < ij.1)).card := by
    apply Finset.card_equiv (Equiv.prodComm (Fin s) (Fin s))
    intro ⟨i, j⟩; simp [Equiv.prodComm]
  have h_union : (Finset.univ : Finset (Fin s)).offDiag =
    Finset.univ.filter (fun ij : Fin s × Fin s => ij.1 < ij.2) ∪
    Finset.univ.filter (fun ij : Fin s × Fin s => ij.2 < ij.1) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (ne_iff_lt_or_gt.mp h).imp id id,
      fun h => h.elim ne_of_lt ne_of_gt⟩
  have h_disj : Disjoint
    (Finset.univ.filter (fun ij : Fin s × Fin s => ij.1 < ij.2))
    (Finset.univ.filter (fun ij : Fin s × Fin s => ij.2 < ij.1)) := by
    rw [Finset.disjoint_filter]
    intro ⟨i, j⟩ _ h1 h2; exact absurd h1 (not_lt.mpr h2.le)
  have h_card_offDiag : (Finset.univ : Finset (Fin s)).offDiag.card = s * s - s := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [h_union, Finset.card_union_of_disjoint h_disj, h_sym] at h_card_offDiag
  have h_ss : s * s - s = s * (s - 1) := by
    cases s with | zero => simp | succ n => simp [Nat.succ_mul]; ring
  omega


/--
[card_lt_pairs_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev card_lt_pairs_eq := @_root_.card_lt_pairs_eq_path

/--
[choose_two_le_sq_div_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma choose_two_le_sq_div_two_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {s : ℕ} :
-- imply
  (Nat.choose s 2 : ℝ) ≤ s ^ 2 / 2 := by
-- proof
  rw [Nat.choose_two_right]
  have : s * (s - 1) ≤ s * s := Nat.mul_le_mul_left s (Nat.sub_le s 1)
  calc (↑(s * (s - 1) / 2) : ℝ)
    ≤ ↑(s * (s - 1)) / 2 := Nat.cast_div_le
    _ ≤ ↑(s * s) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast this
    _ = s ^ 2 / 2 := by push_cast; ring


/--
[choose_two_le_sq_div_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev choose_two_le_sq_div_two := @_root_.choose_two_le_sq_div_two_path

/--
[card_collisionSet_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma card_collisionSet_le_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {s : ℕ}
  {F : Fin s → ZMod p × ZMod p} :
-- imply
  (collisionSet s F).card ≤ s * (s - 1) / 2 := by
-- proof
  classical
  let pairs := Finset.univ.filter (fun ij : Fin s × Fin s => ij.1 < ij.2 ∧ F ij.1 ≠ F ij.2)
  let rootSet (ij : Fin s × Fin s) : Finset (ZMod p) :=
    Finset.univ.filter (fun t => evalAffine (F ij.1) t = evalAffine (F ij.2) t)
  have h_sub : collisionSet s F ⊆ pairs.biUnion rootSet := by
    intro t ht
    simp only [collisionSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨i, j, hij, hne, heq⟩ := ht
    simp only [pairs, rootSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(i, j), ⟨hij, hne⟩, heq⟩
  have h_biUnion := Finset.card_biUnion_le (s := pairs) (t := rootSet)
  have h_each : ∀ ij ∈ pairs, (rootSet ij).card ≤ 1 := by
    intro ⟨i, j⟩ hij
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact card_collision_pair_le_one_path (F i) (F j) hij.2
  have h_sum : ∑ ij ∈ pairs, (rootSet ij).card ≤ pairs.card := by
    calc ∑ ij ∈ pairs, (rootSet ij).card ≤ ∑ ij ∈ pairs, 1 := Finset.sum_le_sum h_each
      _ = pairs.card := by simp
  have h_pairs : pairs.card ≤
    (Finset.univ.filter (fun ij : Fin s × Fin s => ij.1 < ij.2)).card := by
    apply Finset.card_le_card
    intro ⟨i, j⟩ hij
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
    exact hij.1
  rw [card_lt_pairs_eq_path] at h_pairs
  calc (collisionSet s F).card
    ≤ (pairs.biUnion rootSet).card := Finset.card_le_card h_sub
    _ ≤ ∑ ij ∈ pairs, (rootSet ij).card := h_biUnion
    _ ≤ pairs.card := h_sum
    _ ≤ s * (s - 1) / 2 := h_pairs


/--
[card_collisionSet_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev card_collisionSet_le := @_root_.card_collisionSet_le_path

/--
[shoup_bound_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma shoup_bound_le_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {s : ℕ}
  {F : Fin s → ZMod p × ZMod p} :
-- imply
  ((collisionSet s F).card : ℝ) / (Fintype.card (ZMod p)) ≤ s ^ 2 / (2 * p) := by
-- proof
  rw [ZMod.card p]
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have h_card := card_collisionSet_le_path s F
  calc ((collisionSet s F).card : ℝ) / p
    ≤ (s * (s - 1) / 2 : ℕ) / p := by
      apply div_le_div_of_nonneg_right _ hp'.le
      exact_mod_cast h_card
    _ ≤ (s ^ 2 / 2 : ℝ) / p := by
      apply div_le_div_of_nonneg_right _ hp'.le
      calc (↑(s * (s - 1) / 2) : ℝ) ≤ ↑(s * (s - 1)) / 2 := Nat.cast_div_le
        _ ≤ ↑(s * s) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact_mod_cast Nat.mul_le_mul_left s (Nat.sub_le s 1)
        _ = s ^ 2 / 2 := by push_cast; ring
    _ = s ^ 2 / (2 * p) := by ring


/--
[shoup_bound_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev shoup_bound_le := @_root_.shoup_bound_le_path

/--
[shoup_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma shoup_bound_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {s : ℕ}
  {F : Fin s → ZMod p × ZMod p}
-- given
  (hs : 1 ≤ s) :
-- imply
  ((collisionSet s F).card : ℝ) / (Fintype.card (ZMod p)) < s ^ 2 / (2 * p) := by
-- proof
  rw [ZMod.card p]
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have h_card := card_collisionSet_le_path s F
  have h_strict : s * (s - 1) < s * s := by
    have : 0 < s := by omega
    have : s - 1 < s := Nat.sub_lt this Nat.one_pos
    exact Nat.mul_lt_mul_of_pos_left this (by omega)
  calc ((collisionSet s F).card : ℝ) / p
    ≤ (s * (s - 1) / 2 : ℕ) / p := by
      apply div_le_div_of_nonneg_right _ hp'.le
      exact_mod_cast h_card
    _ ≤ ↑(s * (s - 1)) / 2 / p := by
      apply div_le_div_of_nonneg_right _ hp'.le
      exact Nat.cast_div_le
    _ < ↑(s * s) / 2 / p := by
      apply div_lt_div_of_pos_right _ hp'
      apply div_lt_div_of_pos_right _ (by norm_num : (0 : ℝ) < 2)
      exact_mod_cast h_strict
    _ = s ^ 2 / (2 * p) := by push_cast; ring
end Theorem_9_7_Shoup
section Corollary_9_8
variable {p : ℕ} [hp : Fact (Nat.Prime p)]


/--
[shoup_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev shoup_bound := @_root_.shoup_bound_path

/--
[corollary_9_8_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma corollary_9_8_sq_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {s : ℕ}
  {F : Fin s → ZMod p × ZMod p}
-- given
  (h_det : collisionSet s F = Finset.univ) :
-- imply
  2 * (↑p : ℝ) ≤ (↑s : ℝ) ^ 2 := by
-- proof
  have hp' : (0 : ℝ) < ↑p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have h_shoup := shoup_bound_le_path s F
  rw [h_det, Finset.card_univ, ZMod.card p] at h_shoup
  have h1 : (1 : ℝ) ≤ (↑s : ℝ) ^ 2 / (2 * ↑p) :=
    calc (1 : ℝ) = (↑p : ℝ) / (↑p : ℝ) := (div_self (ne_of_gt hp')).symm
      _ ≤ (↑s : ℝ) ^ 2 / (2 * ↑p) := h_shoup
  have h2pos : (0 : ℝ) < 2 * ↑p := by positivity
  have := (le_div_iff₀ h2pos).mp h1; linarith


/--
[corollary_9_8_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev corollary_9_8_sq := @_root_.corollary_9_8_sq_path

/--
[corollary_9_8](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma corollary_9_8_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {s : ℕ}
  {F : Fin s → ZMod p × ZMod p}
-- given
  (h_det : collisionSet s F = Finset.univ) :
-- imply
  √(2 * ↑p) ≤ (↑s : ℝ) := by
-- proof
  have h2 := corollary_9_8_sq_path s F h_det
  calc √(2 * ↑p) ≤ √((↑s : ℝ) ^ 2) := Real.sqrt_le_sqrt h2
    _ = |↑s| := Real.sqrt_sq_eq_abs ↑s
    _ = ↑s := abs_of_nonneg (Nat.cast_nonneg s)
end Corollary_9_8
section Corollary_9_8_Group
variable {N : ℕ} [hN : Fact (Nat.Prime N)]


/--
[corollary_9_8](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev corollary_9_8 := @_root_.corollary_9_8_path

/--
[corollary_9_8_group](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma corollary_9_8_group_path
  {N : ℕ}
  [hN : Fact (Nat.Prime N)]
  {G : Type*}
  [Group G]
  [Fintype G]
  [IsCyclic G]
  {s : ℕ}
  {F : Fin s → ZMod N × ZMod N}
-- given
  (hcard : Fintype.card G = N)
  (h_det : collisionSet s F = Finset.univ) :
-- imply
  √2 * √(↑(Fintype.card G) : ℝ) ≤ (↑s : ℝ) := by
-- proof
  rw [hcard]
  have h := corollary_9_8_path s F h_det
  calc √2 * √(↑N : ℝ) = √(2 * ↑N) := (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _).symm
    _ ≤ ↑s := h


/--
[corollary_9_8_group](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev corollary_9_8_group := @_root_.corollary_9_8_group_path

/--
[corollary_9_8_group_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma corollary_9_8_group_sq_path
  {N : ℕ}
  [hN : Fact (Nat.Prime N)]
  {G : Type*}
  [Group G]
  [Fintype G]
  [IsCyclic G]
  {s : ℕ}
  {F : Fin s → ZMod N × ZMod N}
-- given
  (hcard : Fintype.card G = N)
  (h_det : collisionSet s F = Finset.univ) :
-- imply
  2 * (↑(Fintype.card G) : ℝ) ≤ (↑s : ℝ) ^ 2 := by
-- proof
  rw [hcard]
  exact corollary_9_8_sq_path s F h_det
end Corollary_9_8_Group
section Corollary_9_9
variable {p : ℕ} [hp : Fact (Nat.Prime p)]


/--
[corollary_9_8_group_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev corollary_9_8_group_sq := @_root_.corollary_9_8_group_sq_path

/--
[corollary_9_9](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma corollary_9_9_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {s : ℕ}
  {F : Fin s → ZMod p × ZMod p}
  {r : ℕ}
  {successSet : Finset (ZMod p)}
-- given
  (hr : (r : ℝ) < √(↑p) / Real.log ↑p)
  (h_sub : successSet ⊆ collisionSet s F)
  (h_mc : 1 / 2 ≤ (successSet.card : ℝ) / (Fintype.card (ZMod p))) :
-- imply
  √(↑p) ≤ (↑s : ℝ) ∧ √(↑p) - √(↑p) / Real.log ↑p < (↑s : ℝ) - (↑r : ℝ) := by
-- proof
  have hp' : (0 : ℝ) < ↑p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have h_success_le_collision : (successSet.card : ℝ) / (Fintype.card (ZMod p)) ≤
    ((collisionSet s F).card : ℝ) / (Fintype.card (ZMod p)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card h_sub
  have h_shoup := shoup_bound_le_path s F
  have h1 : (1 : ℝ) / 2 ≤ (↑s : ℝ) ^ 2 / (2 * ↑p) :=
    le_trans h_mc (le_trans h_success_le_collision h_shoup)
  have h2pos : (0 : ℝ) < 2 * ↑p := by positivity
  have h2 : (↑p : ℝ) ≤ (↑s : ℝ) ^ 2 := by
    have h3 : 1 / 2 * (2 * ↑p) ≤ (↑s : ℝ) ^ 2 := by
      rwa [le_div_iff₀ h2pos] at h1
    nlinarith
  have h_core : √(↑p) ≤ (↑s : ℝ) :=
    calc √(↑p) ≤ √((↑s : ℝ) ^ 2) := Real.sqrt_le_sqrt h2
      _ = |↑s| := Real.sqrt_sq_eq_abs ↑s
      _ = ↑s := abs_of_nonneg (Nat.cast_nonneg s)
  exact ⟨h_core, by linarith⟩
end Corollary_9_9
section LargestPrimeFactor


/--
[corollary_9_9](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev corollary_9_9 := @_root_.corollary_9_9_path

/--
[largestPrimeFactor_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma largestPrimeFactor_prime_path
  {N : ℕ}
-- given
  (hN : 1 < N) :
-- imply
  Nat.Prime (largestPrimeFactor N hN) := by
-- proof
  have h := Finset.max'_mem _ (Nat.nonempty_primeFactors.mpr hN)
  exact (Nat.mem_primeFactors.mp h).1


/--
[largestPrimeFactor_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev largestPrimeFactor_prime := @_root_.largestPrimeFactor_prime_path

/--
[le_largestPrimeFactor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma le_largestPrimeFactor_path
  {N q : ℕ}
-- given
  (hN : 1 < N)
  (hq : q ∈ N.primeFactors) :
-- imply
  q ≤ largestPrimeFactor N hN :=
-- proof
  Finset.le_max' _ _ hq


/--
[le_largestPrimeFactor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev le_largestPrimeFactor := @_root_.le_largestPrimeFactor_path

/--
[largestPrimeFactor_prime_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma largestPrimeFactor_prime_eq_path
  {p : ℕ}
-- given
  (hp : Nat.Prime p) :
-- imply
  largestPrimeFactor p hp.one_lt = p := by
-- proof
  simp [largestPrimeFactor, hp.primeFactors]


/--
[largestPrimeFactor_prime_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev largestPrimeFactor_prime_eq := @_root_.largestPrimeFactor_prime_eq_path

/--
[largestPrimeFactor_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma largestPrimeFactor_pos_path
  {N : ℕ}
-- given
  (hN : 1 < N) :
-- imply
  0 < largestPrimeFactor N hN :=
-- proof
  (largestPrimeFactor_prime_path N hN).pos


/--
[largestPrimeFactor_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev largestPrimeFactor_pos := @_root_.largestPrimeFactor_pos_path

/--
[largestPrimeFactor_fact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma largestPrimeFactor_fact_path
  {N : ℕ}
-- given
  (hN : 1 < N) :
-- imply
  Fact (Nat.Prime (largestPrimeFactor N hN)) :=
-- proof
  ⟨largestPrimeFactor_prime_path N hN⟩
end LargestPrimeFactor
section Theorem_9_7_Full
variable {p : ℕ} [hp : Fact (Nat.Prime p)]


/--
[largestPrimeFactor_fact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev largestPrimeFactor_fact := @_root_.largestPrimeFactor_fact_path

/--
[dlp_success_le_collision_prob](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma dlp_success_le_collision_prob_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {s : ℕ}
  {F : Fin s → ZMod p × ZMod p}
  {successSet : Finset (ZMod p)}
-- given
  (h_sub : successSet ⊆ collisionSet s F) :
-- imply
  (successSet.card : ℝ) / (Fintype.card (ZMod p)) ≤ (collisionSet s F).card / (Fintype.card (ZMod p)) := by
-- proof
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card h_sub


/--
[dlp_success_le_collision_prob](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev dlp_success_le_collision_prob := @_root_.dlp_success_le_collision_prob_path

/--
[shoup_theorem_9_7_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma shoup_theorem_9_7_prime_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {s : ℕ}
  {F : Fin s → ZMod p × ZMod p}
  {successSet : Finset (ZMod p)}
-- given
  (h_sub : successSet ⊆ collisionSet s F) :
-- imply
  (successSet.card : ℝ) / (Fintype.card (ZMod p)) ≤ s ^ 2 / (2 * p) :=
-- proof
  calc (successSet.card : ℝ) / (Fintype.card (ZMod p))
    ≤ (collisionSet s F).card / (Fintype.card (ZMod p)) :=
      dlp_success_le_collision_prob_path s F successSet h_sub
    _ ≤ s ^ 2 / (2 * p) := shoup_bound_le_path s F


/--
[shoup_theorem_9_7_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev shoup_theorem_9_7_prime := @_root_.shoup_theorem_9_7_prime_path

/--
[shoup_theorem_9_7_at_largest_prime_factor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma shoup_theorem_9_7_at_largest_prime_factor_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {N : ℕ}
  {s : ℕ}
-- given
  (hN : 1 < N) :
-- imply
  haveI : Fact (Nat.Prime (largestPrimeFactor N hN)) :=
-- proof
  largestPrimeFactor_fact_path N hN
    ∀ (F : Fin s → ZMod (largestPrimeFactor N hN) × ZMod (largestPrimeFactor N hN))
      (successSet : Finset (ZMod (largestPrimeFactor N hN)))
      (_ : successSet ⊆ collisionSet s F),
    (successSet.card : ℝ) / (Fintype.card (ZMod (largestPrimeFactor N hN))) ≤
      s ^ 2 / (2 * ↑(largestPrimeFactor N hN)) := by
    haveI := largestPrimeFactor_fact_path N hN
    intro F ss h
    exact shoup_theorem_9_7_prime_path s F ss h
end Theorem_9_7_Full
section Theorem_9_7_General


/--
[shoup_theorem_9_7_at_largest_prime_factor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev shoup_theorem_9_7_at_largest_prime_factor := @_root_.shoup_theorem_9_7_at_largest_prime_factor_path

/--
[zmod_castHom_kernel_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma zmod_castHom_kernel_card_path
  {N q : ℕ}
  [NeZero N]
-- given
  (hq : Fact (Nat.Prime q))
  (hdvd : q ∣ N) :
-- imply
  (Finset.univ.filter (fun a : ZMod N => ZMod.castHom hdvd (ZMod q) a = 0)).card = N / q := by
-- proof
  classical
  haveI : NeZero q := ⟨hq.out.ne_zero⟩
  set f := ZMod.castHom hdvd (ZMod q)
  set k := (Finset.univ.filter (fun a : ZMod N => f a = 0)).card
  have hfiber_eq : ∀ b : ZMod q,
    (Finset.univ.filter (fun a : ZMod N => f a = b)).card = k := by
    intro b
    obtain ⟨a₀, ha₀⟩ := ZMod.castHom_surjective hdvd b
    apply Finset.card_equiv (Equiv.subRight a₀)
    intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
    exact ⟨fun h => by simp only [f, map_sub, h, ha₀, sub_self],
      fun h => by rw [show f (a - a₀) = f a - f a₀ from map_sub f a a₀] at h
        rwa [ha₀, sub_eq_zero] at h⟩
  have hsum_N : ∑ b : ZMod q,
    (Finset.univ.filter (fun a : ZMod N => f a = b)).card = N := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := f)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [← this, Finset.card_univ, ZMod.card]
  have hsum_pk : ∑ b : ZMod q,
    (Finset.univ.filter (fun a : ZMod N => f a = b)).card = q * k := by
    simp only [hfiber_eq, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [hsum_pk] at hsum_N
  rw [← hsum_N, Nat.mul_div_cancel_left _ (Nat.Prime.pos hq.out)]


/--
[zmod_castHom_kernel_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev zmod_castHom_kernel_card := @_root_.zmod_castHom_kernel_card_path

/--
[zmod_castHom_fiber_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma zmod_castHom_fiber_le_path
  {N q : ℕ}
  [NeZero N]
  {b : ZMod q}
-- given
  (hq : Fact (Nat.Prime q))
  (hdvd : q ∣ N) :
-- imply
  (Finset.univ.filter (fun a : ZMod N => ZMod.castHom hdvd (ZMod q) a = b)).card ≤ N / q := by
-- proof
  classical
  haveI : NeZero q := ⟨hq.out.ne_zero⟩
  obtain ⟨a₀, ha₀⟩ := ZMod.castHom_surjective hdvd b
  have : (Finset.univ.filter (fun a : ZMod N => ZMod.castHom hdvd (ZMod q) a = b)).card =
    (Finset.univ.filter (fun a : ZMod N => ZMod.castHom hdvd (ZMod q) a = 0)).card := by
    apply Finset.card_equiv (Equiv.subRight a₀)
    intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
    exact ⟨fun h => by simp only [map_sub, h, ha₀, sub_self],
      fun h => by rw [map_sub] at h; rwa [ha₀, sub_eq_zero] at h⟩
  rw [this, zmod_castHom_kernel_card_path hq hdvd]


/--
[zmod_castHom_fiber_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev zmod_castHom_fiber_le := @_root_.zmod_castHom_fiber_le_path

/--
[card_le_card_image_mul_div](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma card_le_card_image_mul_div_path
  {N q : ℕ}
  [NeZero N]
  {S : Finset (ZMod N)}
-- given
  (hq : Fact (Nat.Prime q))
  (hdvd : q ∣ N) :
-- imply
  S.card ≤ (S.image (ZMod.castHom hdvd (ZMod q))).card * (N / q) := by
-- proof
  classical
  rw [mul_comm]
  apply Finset.card_le_mul_card_image
  intro b _hb
  calc (S.filter (fun a => ZMod.castHom hdvd (ZMod q) a = b)).card
    ≤ (Finset.univ.filter (fun a : ZMod N => ZMod.castHom hdvd (ZMod q) a = b)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ ≤ N / q := zmod_castHom_fiber_le_path hq hdvd b


/--
[card_le_card_image_mul_div](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev card_le_card_image_mul_div := @_root_.card_le_card_image_mul_div_path

/--
[shoup_theorem_9_7_general_N](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma shoup_theorem_9_7_general_N_path
  {N : ℕ}
  [NeZero N]
  {s : ℕ}
  {successSet : Finset (ZMod N)}
  {F : Fin s → ZMod (largestPrimeFactor N hN) × ZMod (largestPrimeFactor N hN)}
-- given
  (hN : 1 < N)
  (hp : Fact (Nat.Prime (largestPrimeFactor N hN)))
  (h_reduction : successSet.image (projToLargestPrime N hN) ⊆ @collisionSet (largestPrimeFactor N hN) hp s F) :
-- imply
  (successSet.card : ℝ) / (Fintype.card (ZMod N)) ≤ s ^ 2 / (2 * ↑(largestPrimeFactor N hN)) := by
-- proof
  classical
  let lp := largestPrimeFactor N hN
  have hdvd := largestPrimeFactor_dvd N hN
  have hlp_pos : (0 : ℝ) < lp := Nat.cast_pos.mpr (largestPrimeFactor_pos_path N hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h_card_bound := card_le_card_image_mul_div_path hp hdvd successSet
  have hproj_eq : (projToLargestPrime N hN : ZMod N → ZMod lp) =
    (ZMod.castHom hdvd (ZMod lp) : ZMod N → ZMod lp) := rfl
  have h_image_le : (successSet.image (projToLargestPrime N hN)).card ≤
    (@collisionSet lp hp s F).card :=
    Finset.card_le_card h_reduction
  rw [hproj_eq] at h_image_le
  have h_ratio : (successSet.card : ℝ) / N ≤ (@collisionSet lp hp s F).card / lp := by
    rw [div_le_div_iff₀ hN_pos hlp_pos]
    have h_step : successSet.card ≤ (@collisionSet lp hp s F).card * (N / lp) :=
      le_trans h_card_bound (Nat.mul_le_mul_right _ h_image_le)
    have h_div_mul : N / lp * lp = N := Nat.div_mul_cancel hdvd
    calc (successSet.card : ℝ) * lp
      ≤ ((@collisionSet lp hp s F).card * (N / lp) : ℕ) * lp := by
        exact_mod_cast Nat.mul_le_mul_right lp h_step
      _ = (@collisionSet lp hp s F).card * ((N / lp : ℕ) * lp) := by push_cast; ring
      _ = (@collisionSet lp hp s F).card * N := by rw_mod_cast [h_div_mul]
  rw [ZMod.card N]
  calc (successSet.card : ℝ) / N
    ≤ (@collisionSet lp hp s F).card / lp := h_ratio
    _ ≤ s ^ 2 / (2 * lp) := by
      have := @shoup_bound_le_path lp hp s F
      rwa [ZMod.card] at this
end Theorem_9_7_General
section Corollary_9_10
variable {p : ℕ} [hp : Fact (Nat.Prime p)]


/--
[shoup_theorem_9_7_general_N](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev shoup_theorem_9_7_general_N := @_root_.shoup_theorem_9_7_general_N_path

/--
[sum_sq_range_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma sum_sq_range_real_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {n : ℕ} :
-- imply
  (∑ k ∈ Finset.range n, ((↑k : ℝ) ^ 2)) = ↑n * (↑n - 1) * (2 * ↑n - 1) / 6 := by
-- proof
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring


/--
[sum_sq_range_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev sum_sq_range_real := @_root_.sum_sq_range_real_path

/--
[lasVegasExpectedLB_closed_form](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma lasVegasExpectedLB_closed_form_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {p M : ℕ}
-- given
  (hp' : (0 : ℝ) < p) :
-- imply
  lasVegasExpectedLB p M = ↑M - ↑M * (↑M - 1) * (2 * ↑M - 1) / (12 * ↑p) := by
-- proof
  unfold lasVegasExpectedLB
  conv_lhs => arg 2; ext m; rw [show (1 : ℝ) - (↑m : ℝ) ^ 2 / (2 * ↑p) =
    1 - (↑m : ℝ) ^ 2 * (2 * ↑p)⁻¹ from by rw [div_eq_mul_inv]]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_mul, sum_sq_range_real_path]; field_simp; ring


/--
[lasVegasExpectedLB_closed_form](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev lasVegasExpectedLB_closed_form := @_root_.lasVegasExpectedLB_closed_form_path

/--
[lasVegas_shoup_lb](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma lasVegas_shoup_lb_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {M : ℕ}
  {cdf : ℕ → ℝ}
-- given
  (hcdf : ∀ s : ℕ, cdf s ≤ (↑s : ℝ) ^ 2 / (2 * ↑(p : ℕ))) :
-- imply
  lasVegasExpectedLB p M ≤ ∑ m ∈ Finset.range M, (1 - cdf m) := by
-- proof
  apply Finset.sum_le_sum; intro m _; exact sub_le_sub_left (hcdf m) 1


/--
[lasVegas_shoup_lb](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev lasVegas_shoup_lb := @_root_.lasVegas_shoup_lb_path

/--
[lasVegasExpectedLB_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma lasVegasExpectedLB_ge_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {p M : ℕ}
-- given
  (hp' : (0 : ℝ) < p)
  (hM : (↑M : ℝ) ^ 2 ≤ 2 * ↑p)
  (hM1 : 1 ≤ M) :
-- imply
  2 * (↑M : ℝ) / 3 ≤ lasVegasExpectedLB p M := by
-- proof
  rw [lasVegasExpectedLB_closed_form_path p M hp']
  suffices h : ↑M * (↑M - 1) * (2 * ↑M - 1) / (12 * ↑p) ≤ (↑M : ℝ) / 3 by linarith
  by_contra hlt
  push Not at hlt
  have hM_real : (1 : ℝ) ≤ ↑M := by exact_mod_cast hM1
  have : (↑M : ℝ) * (12 * ↑p) < ↑M * (↑M - 1) * (2 * ↑M - 1) * 3 := by
    rwa [div_lt_div_iff₀ (by positivity : (0:ℝ) < 3) (by positivity : (0:ℝ) < 12 * ↑p)] at hlt
  nlinarith [sq_nonneg ((↑M : ℝ) - 1), sq_nonneg (↑M : ℝ),
    sq_nonneg ((↑M : ℝ) * ((↑M : ℝ) - 1))]


/--
[lasVegasExpectedLB_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev lasVegasExpectedLB_ge := @_root_.lasVegasExpectedLB_ge_path

/--
[floor_sqrt_2p_sq_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma floor_sqrt_2p_sq_le_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {p : ℕ} :
-- imply
  (↑⌊√(2 * (↑p : ℝ))⌋₊ : ℝ) ^ 2 ≤ 2 * (↑p : ℝ) := by
-- proof
  nlinarith [Nat.floor_le (Real.sqrt_nonneg (2 * (↑p : ℝ))),
    Real.sq_sqrt (show (0:ℝ) ≤ 2 * ↑p by positivity),
    sq_nonneg (√(2 * (↑p : ℝ)) - ↑⌊√(2 * (↑p : ℝ))⌋₊)]


/--
[floor_sqrt_2p_sq_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev floor_sqrt_2p_sq_le := @_root_.floor_sqrt_2p_sq_le_path

/--
[floor_sqrt_2p_ge_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma floor_sqrt_2p_ge_one_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)] :
-- imply
  1 ≤ ⌊√(2 * (↑p : ℝ))⌋₊ := by
-- proof
  rw [Nat.one_le_iff_ne_zero]; intro h
  have h1 : √(2 * (↑p : ℝ)) < 1 := by
    calc √(2 * (↑p : ℝ)) < ↑⌊√(2 * (↑p : ℝ))⌋₊ + 1 := Nat.lt_floor_add_one _
      _ = 1 := by rw [h]; simp
  have hp_pos : (1 : ℝ) ≤ ↑p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have h2 : 1 ≤ √(2 * (↑p : ℝ)) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith


/--
[floor_sqrt_2p_ge_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev floor_sqrt_2p_ge_one := @_root_.floor_sqrt_2p_ge_one_path

/--
[two_sqrt_two_p_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma two_sqrt_two_p_eq_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {p : ℕ} :
-- imply
  2 * √(2 * (↑p : ℝ)) / 3 = 2 * √2 / 3 * √(↑p : ℝ) := by
-- proof
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring


/--
[two_sqrt_two_p_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev two_sqrt_two_p_eq := @_root_.two_sqrt_two_p_eq_path

/--
[corollary_9_10](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma corollary_9_10_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {cdf : ℕ → ℝ}
-- given
  (hcdf : ∀ s : ℕ, cdf s ≤ (↑s : ℝ) ^ 2 / (2 * ↑(p : ℕ))) :
-- imply
  2 * √2 / 3 * √(↑p : ℝ) - 2 / 3 ≤ ∑ m ∈ Finset.range ⌊√(2 * (↑p : ℝ))⌋₊, (1 - cdf m) := by
-- proof
  have hp' : (0 : ℝ) < ↑p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  rw [← two_sqrt_two_p_eq_path]
  have h_floor_lb : 2 * √(2 * ↑p) / 3 - 2 / 3 ≤ 2 * ↑⌊√(2 * (↑p : ℝ))⌋₊ / 3 := by
    linarith [Nat.sub_one_lt_floor (√(2 * (↑p : ℝ)))]
  calc 2 * √(2 * ↑p) / 3 - 2 / 3
    ≤ 2 * ↑⌊√(2 * (↑p : ℝ))⌋₊ / 3 := h_floor_lb
    _ ≤ lasVegasExpectedLB p ⌊√(2 * (↑p : ℝ))⌋₊ :=
      lasVegasExpectedLB_ge_path p _ hp' (floor_sqrt_2p_sq_le_path p) floor_sqrt_2p_ge_one_path
    _ ≤ ∑ m ∈ Finset.range ⌊√(2 * (↑p : ℝ))⌋₊, (1 - cdf m) :=
      lasVegas_shoup_lb_path _ cdf hcdf
end Corollary_9_10
section Corollary_9_10
variable {p : ℕ} [hp : Fact (Nat.Prime p)]


/--
[corollary_9_10](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev corollary_9_10 := @_root_.corollary_9_10_path

/--
[tail_sum_le_nat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma tail_sum_le_nat_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  [Fintype α]
  {f : α → ℕ}
  {M : ℕ} :
-- imply
  ∑ m ∈ Finset.range M, (Finset.univ.filter (fun x => m < f x)).card ≤ ∑ x : α, f x := by
-- proof
  classical
  have hcard : ∀ m, (Finset.univ.filter (fun x => m < f x)).card =
    ∑ x : α, (if m < f x then 1 else 0 : ℕ) := by
    intro m; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [hcard, Finset.sum_comm (s := Finset.range M) (t := Finset.univ)]
  apply Finset.sum_le_sum; intro x _
  have heq : ∑ m ∈ Finset.range M, (if m < f x then 1 else 0 : ℕ) =
    ((Finset.range M).filter (· < f x)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [heq]
  calc ((Finset.range M).filter (· < f x)).card
    ≤ (Finset.range (f x)).card := Finset.card_le_card (fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2)
    _ = f x := Finset.card_range _


/--
[tail_sum_le_nat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev tail_sum_le_nat := @_root_.tail_sum_le_nat_path

/--
[sum_falling_range_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma sum_falling_range_real_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {n : ℕ} :
-- imply
  (∑ k ∈ Finset.range n, ((↑k : ℝ) * (↑k - 1))) = ↑n * (↑n - 1) * (↑n - 2) / 3 := by
-- proof
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring


/--
[sum_falling_range_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev sum_falling_range_real := @_root_.sum_falling_range_real_path

/--
[corollary_9_10_expected_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma corollary_9_10_expected_bound_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)] :
-- imply
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ZMod p → ℕ), (∀ s : ℕ, (Finset.univ.filter (fun t : ZMod p => w t ≤ s)).card ≤ s * (s - 1) / 2) → 2 * √(2 * ↑p) / 3 ≤ (∑ t : ZMod p, (w t : ℝ)) / ↑p := by
-- proof
  intro p hp w hw
  have hp_pos : (0 : ℝ) < ↑p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  let N := ⌊√(2 * (↑p : ℝ))⌋₊
  let M := N + 1
  have hM_gt : √(2 * (↑p : ℝ)) < (↑M : ℝ) := by
    show √(2 * (↑p : ℝ)) < ↑(⌊√(2 * (↑p : ℝ))⌋₊ + 1)
    exact_mod_cast Nat.lt_floor_add_one (√(2 * (↑p : ℝ)))
  have hN_sq : (↑N : ℝ) ^ 2 ≤ 2 * ↑p := by
    show (↑⌊√(2 * (↑p : ℝ))⌋₊ : ℝ) ^ 2 ≤ 2 * ↑p
    nlinarith [Nat.floor_le (Real.sqrt_nonneg (2 * (↑p : ℝ))),
      Real.sq_sqrt (show (0:ℝ) ≤ 2 * ↑p by positivity),
      sq_nonneg (√(2 * (↑p : ℝ)) - ↑⌊√(2 * (↑p : ℝ))⌋₊)]
  suffices h_main : 2 * (↑M : ℝ) / 3 ≤ (∑ t : ZMod p, (w t : ℝ)) / ↑p by
    have : 2 * √(2 * (↑p : ℝ)) / 3 < 2 * (↑M : ℝ) / 3 := by
      apply div_lt_div_of_pos_right _ (by positivity : (0:ℝ) < 3); linarith
    linarith
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 3) hp_pos]
  have h_tail : (∑ m ∈ Finset.range M,
    ((Finset.univ.filter (fun t : ZMod p => m < w t)).card : ℝ)) ≤
    ∑ t : ZMod p, (w t : ℝ) := by exact_mod_cast tail_sum_le_nat_path w M
  have h_term : ∀ m : ℕ, m ∈ Finset.range M →
    (↑p : ℝ) - ↑m * (↑m - 1) / 2 ≤
    ((Finset.univ.filter (fun t : ZMod p => m < w t)).card : ℝ) := by
    intro m _
    have hcomp : Finset.univ.filter (fun t : ZMod p => m < w t) =
      Finset.univ \ Finset.univ.filter (fun t : ZMod p => w t ≤ m) := by
      ext t; simp [not_le]
    have hcard_le : (Finset.univ.filter (fun t : ZMod p => w t ≤ m)).card ≤ p :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, ZMod.card])
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_univ, ZMod.card, Nat.cast_sub hcard_le]
    have : ((Finset.univ.filter (fun t : ZMod p => w t ≤ m)).card : ℝ) ≤
      ↑m * (↑m - 1) / 2 := by
      calc ((Finset.univ.filter (fun t : ZMod p => w t ≤ m)).card : ℝ)
        ≤ ↑(m * (m - 1) / 2) := by exact_mod_cast hw m
        _ ≤ ↑(m * (m - 1)) / 2 := Nat.cast_div_le
        _ ≤ ↑m * (↑m - 1) / 2 := by
          obtain _ | k := m
          · simp
          · simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ]; linarith
    linarith
  have h_sum_lb : ∑ m ∈ Finset.range M, (↑p - ↑m * (↑m - 1) / 2 : ℝ) ≤
    ∑ m ∈ Finset.range M, ((Finset.univ.filter (fun t : ZMod p => m < w t)).card : ℝ) :=
    Finset.sum_le_sum h_term
  have h_closed : ∑ m ∈ Finset.range M, (↑p - ↑m * (↑m - 1) / 2 : ℝ) =
    ↑M * ↑p - ↑M * (↑M - 1) * (↑M - 2) / 6 := by
    conv_lhs => arg 2; ext m; rw [show (↑p : ℝ) - ↑m * (↑m - 1) / 2 =
      ↑p - ↑m * (↑m - 1) * (1/2) from by ring]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [show ∑ m ∈ Finset.range M, ((↑m : ℝ) * (↑m - 1) * (1/2)) =
      (∑ m ∈ Finset.range M, ((↑m : ℝ) * (↑m - 1))) * (1/2) from by
      rw [← Finset.sum_mul]]
    rw [sum_falling_range_real_path]; ring
  have h_arith : (2 : ℝ) * ↑M * ↑p ≤
    3 * (↑M * ↑p - ↑M * (↑M - 1) * (↑M - 2) / 6) := by
    have hM1 : (↑M : ℝ) - 1 = ↑N := by
      show (↑(N + 1) : ℝ) - 1 = ↑N; push_cast; ring
    have hM2 : (↑M : ℝ) - 2 = ↑N - 1 := by
      show (↑(N + 1) : ℝ) - 2 = ↑N - 1; push_cast; ring
    rw [hM1, hM2]
    nlinarith [sq_nonneg (↑N : ℝ)]
  calc (2 : ℝ) * ↑M * ↑p
    ≤ 3 * (↑M * ↑p - ↑M * (↑M - 1) * (↑M - 2) / 6) := h_arith
    _ = 3 * (∑ m ∈ Finset.range M, (↑p - ↑m * (↑m - 1) / 2 : ℝ)) := by rw [h_closed]
    _ ≤ 3 * (∑ m ∈ Finset.range M,
      ((Finset.univ.filter (fun t : ZMod p => m < w t)).card : ℝ)) := by linarith
    _ ≤ 3 * (∑ t : ZMod p, (w t : ℝ)) := by linarith
    _ = (∑ t : ZMod p, (w t : ℝ)) * 3 := by ring
end Corollary_9_10
section Corollary_9_11
variable {p : ℕ} [hp : Fact (Nat.Prime p)]


/--
[corollary_9_10_expected_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev corollary_9_10_expected_bound := @_root_.corollary_9_10_expected_bound_path

/--
[las_vegas_count_solved_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma las_vegas_count_solved_le_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {w : ZMod p → ℕ}
-- given
  (hw : LasVegasShoupConstraint w) :
-- imply
  (Finset.univ.filter (fun t : ZMod p => w t ≤ Nat.sqrt p)).card ≤ p / 2 := by
-- proof
  calc (Finset.univ.filter (fun t : ZMod p => w t ≤ Nat.sqrt p)).card
    ≤ Nat.sqrt p * (Nat.sqrt p - 1) / 2 := hw (Nat.sqrt p)
    _ ≤ Nat.sqrt p * Nat.sqrt p / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ ≤ p / 2 := by
      apply Nat.div_le_div_right
      have h := Nat.sqrt_le' p; rw [sq] at h; exact h


/--
[las_vegas_count_solved_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev las_vegas_count_solved_le := @_root_.las_vegas_count_solved_le_path

/--
[las_vegas_count_unsolved_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma las_vegas_count_unsolved_ge_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {w : ZMod p → ℕ}
-- given
  (hw : LasVegasShoupConstraint w) :
-- imply
  p / 2 ≤ (Finset.univ.filter (fun t : ZMod p => Nat.sqrt p < w t)).card := by
-- proof
  have huniv : (Finset.univ : Finset (ZMod p)).card = p := by
    rw [Finset.card_univ, ZMod.card p]
  have hcomp : Finset.univ.filter (fun t : ZMod p => Nat.sqrt p < w t) =
    Finset.univ \ Finset.univ.filter (fun t : ZMod p => w t ≤ Nat.sqrt p) := by
    ext t; simp
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), huniv]
  have := las_vegas_count_solved_le_path w hw; omega


/--
[las_vegas_count_unsolved_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev las_vegas_count_unsolved_ge := @_root_.las_vegas_count_unsolved_ge_path

/--
[las_vegas_sum_lower_bound_nat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma las_vegas_sum_lower_bound_nat_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {w : ZMod p → ℕ}
-- given
  (hw : LasVegasShoupConstraint w) :
-- imply
  (Nat.sqrt p + 1) * (p / 2) ≤ ∑ t : ZMod p, w t := by
-- proof
  let S := Finset.univ.filter (fun t : ZMod p => Nat.sqrt p < w t)
  calc (Nat.sqrt p + 1) * (p / 2)
    ≤ (Nat.sqrt p + 1) * S.card :=
      Nat.mul_le_mul_left _ (las_vegas_count_unsolved_ge_path w hw)
    _ = ∑ _t ∈ S, (Nat.sqrt p + 1) := by rw [Finset.sum_const]; ring
    _ ≤ ∑ t ∈ S, w t := by
      apply Finset.sum_le_sum; intro t ht
      simp only [S, Finset.mem_filter] at ht; omega
    _ ≤ ∑ t : ZMod p, w t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)


/--
[las_vegas_sum_lower_bound_nat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev las_vegas_sum_lower_bound_nat := @_root_.las_vegas_sum_lower_bound_nat_path

/--
[real_sqrt_le_nat_sqrt_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma real_sqrt_le_nat_sqrt_succ_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {n : ℕ} :
-- imply
  √(↑n : ℝ) ≤ ↑(Nat.sqrt n) + 1 := by
-- proof
  have h : (n : ℝ) ≤ (↑(Nat.sqrt n) + 1) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  calc √(↑n : ℝ) ≤ √((↑(Nat.sqrt n) + 1) ^ 2) := Real.sqrt_le_sqrt h
    _ = |↑(Nat.sqrt n) + 1| := Real.sqrt_sq_eq_abs _
    _ = ↑(Nat.sqrt n) + 1 := abs_of_nonneg (by positivity)


/--
[real_sqrt_le_nat_sqrt_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev real_sqrt_le_nat_sqrt_succ := @_root_.real_sqrt_le_nat_sqrt_succ_path

/--
[corollary_9_11_quantitative](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma corollary_9_11_quantitative_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {w : ZMod p → ℕ}
-- given
  (hw : LasVegasShoupConstraint w) :
-- imply
  (↑(Nat.sqrt p + 1) : ℝ) * ↑(p / 2) / ↑p ≤ (∑ t : ZMod p, (w t : ℝ)) / ↑p := by
-- proof
  have hp' : (0 : ℝ) < ↑p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  apply div_le_div_of_nonneg_right _ hp'.le
  have h := las_vegas_sum_lower_bound_nat_path w hw
  calc (↑(Nat.sqrt p + 1) : ℝ) * ↑(p / 2)
    = ↑((Nat.sqrt p + 1) * (p / 2)) := by push_cast; ring
    _ ≤ ↑(∑ t : ZMod p, w t) := by exact_mod_cast h
    _ = ∑ t : ZMod p, (w t : ℝ) := by push_cast; rfl


/--
[corollary_9_11_quantitative](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev corollary_9_11_quantitative := @_root_.corollary_9_11_quantitative_path

/--
[corollary_9_11_precise_constant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma corollary_9_11_precise_constant_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)] :
-- imply
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ZMod p → ℕ), LasVegasShoupConstraint w → √(2 * ↑p) / 2 ≤ (∑ t : ZMod p, (w t : ℝ)) / ↑p := by
-- proof
  intro p hp w hw
  have h10 := corollary_9_10_expected_bound_path p w hw
  have hsq : 0 ≤ √(2 * ↑p) := Real.sqrt_nonneg _
  nlinarith


/--
[corollary_9_11_precise_constant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev corollary_9_11_precise_constant := @_root_.corollary_9_11_precise_constant_path

/--
[corollary_9_11](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma corollary_9_11_path
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {w : ZMod p → ℕ}
-- given
  (hw : LasVegasShoupConstraint w) :
-- imply
  √2 / 2 * √(↑p : ℝ) ≤ (∑ t : ZMod p, (w t : ℝ)) / ↑p := by
-- proof
  have h := corollary_9_11_precise_constant_path p w hw
  have heq : √(2 * (↑p : ℝ)) / 2 = √2 / 2 * √(↑p : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring
  rwa [heq] at h
end Corollary_9_11
section Algorithm_9_6
variable {G : Type*} [AddCommGroup G]
variable {N : ℕ} [NeZero N]


/--
[corollary_9_11](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev corollary_9_11 := @_root_.corollary_9_11_path

/--
[pollardRhoDP_collision_relation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma pollardRhoDP_collision_relation_path
  [AddCommGroup G]
  {N : ℕ}
  [NeZero N]
  [Module (ZMod N) G]
  {dpCfg : PollardRhoDPConfig G N}
  {t₁ t₂ : PollardRhoTriple N G}
-- given
  (h₁ : t₁.IsValid dpCfg.toPollardRhoConfig)
  (h₂ : t₂.IsValid dpCfg.toPollardRhoConfig)
  (hcoll : dpCfg.IsCollision t₁ t₂) :
-- imply
  (t₁.a - t₂.a) • dpCfg.α = (t₂.b - t₁.b) • dpCfg.β :=
-- proof
  pollardRho_collision_relation_path dpCfg.toPollardRhoConfig t₁ t₂ h₁ h₂ hcoll.2.2


/--
[pollardRhoDP_collision_relation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev pollardRhoDP_collision_relation := @_root_.pollardRhoDP_collision_relation_path

/--
[pollardRhoDP_dlog_extraction](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma pollardRhoDP_dlog_extraction_path
  [AddCommGroup G]
  {N : ℕ}
  [NeZero N]
  [Module (ZMod N) G]
  {dpCfg : PollardRhoDPConfig G N}
  {t₁ t₂ : PollardRhoTriple N G}
-- given
  (h₁ : t₁.IsValid dpCfg.toPollardRhoConfig)
  (h₂ : t₂.IsValid dpCfg.toPollardRhoConfig)
  (hcoll : dpCfg.IsCollision t₁ t₂)
  (hinv : IsUnit (t₂.b - t₁.b)) :
-- imply
  dpCfg.β = ((t₂.b - t₁.b)⁻¹ * (t₁.a - t₂.a)) • dpCfg.α := by
-- proof
  have key := pollardRhoDP_collision_relation_path dpCfg t₁ t₂ h₁ h₂ hcoll
  have step := congr_arg ((t₂.b - t₁.b)⁻¹ • ·) key
  simp only [← mul_smul] at step
  rwa [ZMod.inv_mul_of_unit _ hinv, one_smul] at step


/--
[pollardRhoDP_dlog_extraction](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev pollardRhoDP_dlog_extraction := @_root_.pollardRhoDP_dlog_extraction_path

/--
[pollardRhoDP_iter_preserves_invariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma pollardRhoDP_iter_preserves_invariant_path
  [AddCommGroup G]
  {N : ℕ}
  [NeZero N]
  [Module (ZMod N) G]
  {dpCfg : PollardRhoDPConfig G N}
  {t₀ : PollardRhoTriple N G}
  {n : ℕ}
-- given
  (hpart : dpCfg.toPollardRhoConfig.PartitionValid)
  (h₀ : t₀.IsValid dpCfg.toPollardRhoConfig) :
-- imply
  (pollardRhoIter dpCfg.toPollardRhoConfig t₀ n).IsValid dpCfg.toPollardRhoConfig :=
-- proof
  pollardRhoIter_preserves_invariant_path dpCfg.toPollardRhoConfig t₀ hpart h₀ n


/--
[pollardRhoDP_iter_preserves_invariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev pollardRhoDP_iter_preserves_invariant := @_root_.pollardRhoDP_iter_preserves_invariant_path

/--
[pollardRhoDP_correctness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma pollardRhoDP_correctness_path
  [AddCommGroup G]
  {N : ℕ}
  [NeZero N]
  [Module (ZMod N) G]
  {dpCfg : PollardRhoDPConfig G N}
  {t₀ : PollardRhoTriple N G}
  {j k : ℕ}
-- given
  (hpart : dpCfg.toPollardRhoConfig.PartitionValid)
  (h₀ : t₀.IsValid dpCfg.toPollardRhoConfig)
  (hcoll : dpCfg.IsCollision (pollardRhoIter dpCfg.toPollardRhoConfig t₀ j) (pollardRhoIter dpCfg.toPollardRhoConfig t₀ k))
  (hinv : IsUnit ((pollardRhoIter dpCfg.toPollardRhoConfig t₀ k).b - (pollardRhoIter dpCfg.toPollardRhoConfig t₀ j).b)) :
-- imply
  dpCfg.β = (((pollardRhoIter dpCfg.toPollardRhoConfig t₀ k).b - (pollardRhoIter dpCfg.toPollardRhoConfig t₀ j).b)⁻¹ * ((pollardRhoIter dpCfg.toPollardRhoConfig t₀ j).a - (pollardRhoIter dpCfg.toPollardRhoConfig t₀ k).a)) • dpCfg.α :=
-- proof
  pollardRhoDP_dlog_extraction_path dpCfg _ _
    (pollardRhoDP_iter_preserves_invariant_path dpCfg t₀ hpart h₀ j)
    (pollardRhoDP_iter_preserves_invariant_path dpCfg t₀ hpart h₀ k)
    hcoll hinv


/--
[pollardRhoDP_correctness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev pollardRhoDP_correctness := @_root_.pollardRhoDP_correctness_path

/--
[pollardRhoDP_all_distinguished](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma pollardRhoDP_all_distinguished_path
  [AddCommGroup G]
  {N : ℕ}
  [NeZero N]
  [Module (ZMod N) G]
  {dpCfg : PollardRhoDPConfig G N}
  {t : PollardRhoTriple N G}
-- given
  (hB : ∀ g : G, dpCfg.B g = true) :
-- imply
  t.IsDistinguished dpCfg :=
-- proof
  hB t.γ
end Algorithm_9_6


/--
[pollardRhoDP_all_distinguished](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
public abbrev pollardRhoDP_all_distinguished := @_root_.pollardRhoDP_all_distinguished_path

/--
[largestPrimeFactor_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECDLP.lean)
-/
@[path]
private lemma largestPrimeFactor_dvd_eq_path
  {N : ℕ}
-- given
  (hN : 1 < N) :
-- imply
  largestPrimeFactor N hN ∣ N := by
-- proof
  apply largestPrimeFactor_dvd N hN


-- created on 2026-10-23
-- updated on 2026-12-30