module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.Theorem11_1
open PadicInt Polynomial
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[exists_nontrivial_zero_mod_p](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
@[path]
private lemma main
  {p : ℕ}
  [hp : Fact p.Prime]
  {n : ℕ}
  {a : Fin n → ZMod p}
-- given
  (hn : 2 < n) :
-- imply
  ∃ y : Fin n → ZMod p, (∃ i, y i ≠ 0) ∧ ∑ i, a i * (y i) ^ 2 = 0 := by
-- proof
  classical
  set S := {x : Fin n → ZMod p // MvPolynomial.eval x (diagQuadMvPoly a) = 0}
  have hdeg : (diagQuadMvPoly a).totalDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    calc (diagQuadMvPoly a).totalDegree ≤ 2 := by
          apply MvPolynomial.totalDegree_finsetSum_le; intro i _
          calc (MvPolynomial.C (a i) * MvPolynomial.X i ^ 2).totalDegree
              ≤ (MvPolynomial.C (a i)).totalDegree + (MvPolynomial.X i ^ 2).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ ≤ 0 + 2 := by
                gcongr
                · exact le_of_eq (MvPolynomial.totalDegree_C _)
                · simp
            _ = 2 := by omega
      _ < n := hn
  have hchar : p ∣ Fintype.card S := char_dvd_card_solutions p hdeg
  have hzero : MvPolynomial.eval 0 (diagQuadMvPoly a) = 0 := by
    simp [diagQuadMvPoly, map_sum]
  have hcard_pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨0, hzero⟩⟩
  have hcard_ge : 2 ≤ Fintype.card S :=
    le_trans hp.out.two_le (Nat.le_of_dvd hcard_pos hchar)
  have hexists : ∃ x : S, x.val ≠ 0 := by
    by_contra hall; push Not at hall
    have : Fintype.card S ≤ 1 := by
      rw [Fintype.card_le_one_iff]; intro ⟨a', ha'⟩ ⟨b', hb'⟩
      ext1; rw [hall ⟨a', ha'⟩, hall ⟨b', hb'⟩]
    omega
  obtain ⟨⟨y, hy⟩, hyne⟩ := hexists
  refine ⟨y, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hyne; exact ⟨i, by simpa using hi⟩
  · simp only [diagQuadMvPoly, map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
          MvPolynomial.eval_X, MvPolynomial.eval_C] at hy; exact hy


/--
[exists_nontrivial_zero_mod_p](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
public abbrev exists_nontrivial_zero_mod_p := @_root_.main

/--
[norm_natCast_eq_one_of_not_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
@[path]
private lemma norm_natCast_eq_one_of_not_dvd_path
  {p : ℕ}
  [hp : Fact p.Prime]
  {n : ℕ}
-- given
  (hn : ¬ (p ∣ n)) :
-- imply
  ‖(n : ℤ_[p])‖ = 1 := by
-- proof
  apply le_antisymm (norm_le_one _)
  rw [not_lt.symm]
  intro hlt
  have hdvd : (p : ℤ_[p]) ∣ (n : ℤ_[p]) := (norm_lt_one_iff_dvd _).mp hlt
  have hmem : (n : ℤ_[p]) ∈ RingHom.ker toZMod := by
    rw [ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact hdvd
  rw [RingHom.mem_ker, map_natCast] at hmem
  exact hn ((ZMod.natCast_eq_zero_iff n p).mp hmem)


/--
[norm_natCast_eq_one_of_not_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
public abbrev norm_natCast_eq_one_of_not_dvd := @_root_.norm_natCast_eq_one_of_not_dvd_path

/--
[norm_mul_padic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
@[path]
private lemma norm_mul_padic_path
  {p : ℕ}
  [hp : Fact p.Prime]
  {a b : ℤ_[p]} :
-- imply
  ‖a * b‖ = ‖a‖ * ‖b‖ := by
-- proof
  simp only [norm_def, PadicInt.coe_mul]
  exact Padic.padicNormE.mul _ _


/--
[norm_mul_padic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
public abbrev norm_mul_padic := @_root_.norm_mul_padic_path

/--
[norm_unit_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
@[path]
private lemma norm_unit_eq_one_path
  {p : ℕ}
  [hp : Fact p.Prime]
  {u : ℤ_[p]ˣ} :
-- imply
  ‖(u : ℤ_[p])‖ = 1 := by
-- proof
  rw [← PadicInt.isUnit_iff]; exact u.isUnit


/--
[norm_unit_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
public abbrev norm_unit_eq_one := @_root_.norm_unit_eq_one_path

/--
[quadPoly_aeval](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
@[path]
private lemma quadPoly_aeval_path
  {p : ℕ}
  [hp : Fact p.Prime]
  {a c t : ℤ_[p]} :
-- imply
  Polynomial.aeval t (quadPoly a c) = c + a * t ^ 2 := by
-- proof
  simp [quadPoly, map_add, map_mul, map_pow, aeval_X, aeval_C]


/--
[quadPoly_aeval](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
public abbrev quadPoly_aeval := @_root_.quadPoly_aeval_path

/--
[quadPoly_derivative_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
@[path]
private lemma quadPoly_derivative_eq_path
  {p : ℕ}
  [hp : Fact p.Prime]
  {a c : ℤ_[p]} :
-- imply
  (quadPoly a c).derivative = Polynomial.C (2 * a) * Polynomial.X := by
-- proof
  simp [quadPoly, derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X]
  ring


/--
[quadPoly_derivative_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
public abbrev quadPoly_derivative_eq := @_root_.quadPoly_derivative_eq_path

/--
[quadPoly_aeval_derivative](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
@[path]
private lemma quadPoly_aeval_derivative_path
  {p : ℕ}
  [hp : Fact p.Prime]
  {a c t : ℤ_[p]} :
-- imply
  Polynomial.aeval t (quadPoly a c).derivative = 2 * a * t := by
-- proof
  rw [quadPoly_derivative_eq_path]
  simp [map_mul, aeval_C, aeval_X]


/--
[quadPoly_aeval_derivative](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
public abbrev quadPoly_aeval_derivative := @_root_.quadPoly_aeval_derivative_path

/--
[diagonal_unit_form_represents_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Theorem11_1.lean)
-/
@[path]
private lemma diagonal_unit_form_represents_zero_path
  {p : ℕ}
  [hp : Fact p.Prime]
  {n : ℕ}
  {a : Fin n → ℤ_[p]ˣ}
-- given
  (hodd : p ≠ 2)
  (hn : 2 < n) :
-- imply
  ∃ x : Fin n → ℚ_[p], (∃ i, x i ≠ 0) ∧ ∑ i, (a i : ℚ_[p]) * x i ^ 2 = 0 := by
-- proof
  set ā : Fin n → ZMod p := fun i => toZMod (a i : ℤ_[p]) with hā_def

  obtain ⟨y, ⟨j, hyj⟩, hsum⟩ := main (a := ā) hn

  set ŷ : Fin n → ℤ_[p] := fun i => ((ZMod.val (y i) : ℕ) : ℤ_[p]) with hŷ_def

  have hsum_ker : ∑ i, (a i : ℤ_[p]) * ŷ i ^ 2 ∈ RingHom.ker toZMod := by
    rw [RingHom.mem_ker, map_sum]
    simp_rw [map_mul, map_pow, show ∀ i, toZMod (ŷ i) = y i from
      fun i => by simp [hŷ_def]]
    exact hsum
  have hsum_lt : ‖∑ i, (a i : ℤ_[p]) * ŷ i ^ 2‖ < 1 := by
    rw [ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hsum_ker
    exact (norm_lt_one_iff_dvd _).mpr hsum_ker

  have hyj_norm : ‖ŷ j‖ = 1 := by
    apply norm_natCast_eq_one_of_not_dvd_path
    intro hdvd
    exact hyj (by rw [← ZMod.val_eq_zero]; exact Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _))


  set c := ∑ i, (a i : ℤ_[p]) * ŷ i ^ 2 - (a j : ℤ_[p]) * ŷ j ^ 2 with hc_def

  have hg_eval : Polynomial.aeval (ŷ j) (quadPoly (a j : ℤ_[p]) c) =
      ∑ i, (a i : ℤ_[p]) * ŷ i ^ 2 := by
    rw [quadPoly_aeval_path, hc_def]; ring

  have hderiv_eval : Polynomial.aeval (ŷ j) (quadPoly (a j : ℤ_[p]) c).derivative =
      2 * (a j : ℤ_[p]) * ŷ j := by
    exact quadPoly_aeval_derivative_path

  have hderiv_norm : ‖Polynomial.aeval (ŷ j) (quadPoly (a j : ℤ_[p]) c).derivative‖ = 1 := by
    rw [hderiv_eval, norm_mul_padic_path, norm_mul_padic_path]
    have h2 : ‖(2 : ℤ_[p])‖ = 1 := by
      apply norm_natCast_eq_one_of_not_dvd_path
      intro h
      have : p ≤ 2 := Nat.le_of_dvd (by omega) h
      have : 2 ≤ p := hp.out.two_le
      omega
    rw [h2, norm_unit_eq_one_path, hyj_norm, mul_one, mul_one]

  have hhensel_cond : ‖Polynomial.aeval (ŷ j) (quadPoly (a j : ℤ_[p]) c)‖ <
      ‖Polynomial.aeval (ŷ j) (quadPoly (a j : ℤ_[p]) c).derivative‖ ^ 2 := by
    rw [hg_eval, hderiv_norm]; simp; exact hsum_lt

  obtain ⟨z, hz_root, _, _, _⟩ := hensels_lemma hhensel_cond

  have hz_eq : c + (a j : ℤ_[p]) * z ^ 2 = 0 := by
    have := hz_root; rwa [quadPoly_aeval_path] at this

  set x : Fin n → ℚ_[p] := fun i => if i = j then (z : ℚ_[p]) else (ŷ i : ℚ_[p])
  refine ⟨x, ?_, ?_⟩
  ·
    refine ⟨j, ?_⟩
    simp only [x, ite_true]
    apply PadicInt.coe_ne_zero.mpr
    intro hz; subst hz
    have hc_zero : c = 0 := by
      rwa [quadPoly_aeval_path, zero_pow (two_ne_zero), mul_zero, add_zero] at hz_root
    have hsum_eq : ∑ i, (a i : ℤ_[p]) * ŷ i ^ 2 = (a j : ℤ_[p]) * ŷ j ^ 2 := by
      have h := hc_def
      rw [hc_zero] at h

      exact sub_eq_zero.mp h.symm
    have : ‖(a j : ℤ_[p]) * ŷ j ^ 2‖ = 1 := by
      rw [norm_mul_padic_path, norm_unit_eq_one_path, sq, norm_mul_padic_path, hyj_norm, mul_one, one_mul]
    linarith [hsum_eq ▸ hsum_lt]
  ·


    have hzp : (a j : ℤ_[p]) * z ^ 2 +
        ∑ i ∈ Finset.univ.erase j, (a i : ℤ_[p]) * ŷ i ^ 2 = 0 := by
      have hc' : ∑ i ∈ Finset.univ.erase j, (a i : ℤ_[p]) * ŷ i ^ 2 = c := by
        rw [hc_def, ← Finset.add_sum_erase Finset.univ
          (fun i => (a i : ℤ_[p]) * ŷ i ^ 2) (Finset.mem_univ j)]
        ring
      rw [hc', add_comm]; exact hz_eq

    have := congr_arg (fun x : ℤ_[p] => (x : ℚ_[p])) hzp
    simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_sum,
      PadicInt.coe_zero] at this

    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [x, ite_true]
    convert this using 1
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]


-- created on 2026-10-23
-- updated on 2026-12-30