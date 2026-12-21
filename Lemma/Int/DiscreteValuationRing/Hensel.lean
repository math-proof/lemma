module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Mathlib.RingTheory.Henselian
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Polynomial IsLocalRing Ring IsDiscreteValuationRing


/--
[addVal_lt_addVal_add_of_mem_maximalIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
@[path]
private lemma main
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {d q : A}
-- given
  (h_d : d ≠ 0)
  (h_q : q ∈ IsLocalRing.maximalIdeal A) :
-- imply
  addVal A d < addVal A d + addVal A q := by
-- proof
  have hd_top : addVal A d ≠ ⊤ := by
    intro htop
    exact h_d ((addVal_eq_top_iff).mp htop)
  have hq_pos : (0 : ℕ∞) < addVal A q := by
    rw [pos_iff_ne_zero]
    intro h
    have hqu := addVal_eq_zero_iff.mp h
    rw [mem_maximalIdeal, mem_nonunits_iff] at h_q
    exact h_q hqu
  calc
    _ = addVal A d + 0 := (add_zero _).symm
    _ < addVal A d + addVal A q := by
      exact WithTop.add_lt_add_left hd_top hq_pos

/--
[Polynomial.exists_isRoot_sub_mem_maximalIdeal_of_isUnit_derivative](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
private lemma exists_isRoot_sub_mem_maximalIdeal_of_isUnit_derivative_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {f : A[X]}
  {a₀ : A}
-- given
  (h₀ : f.eval a₀ ∈ IsLocalRing.maximalIdeal A)
  (h₁ : IsUnit (f.derivative.eval a₀)) :
-- imply
  ∃ a : A, f.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal A := by
-- proof
  classical
  set I := IsLocalRing.maximalIdeal A
  set f' := derivative f
  let c (n : ℕ) : A :=
    Nat.recOn n a₀ fun _ b => b - f.eval b * Ring.inverse (f'.eval b)
  have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * Ring.inverse (f'.eval (c n)) := by
    intro n; simp only [c]
  have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [hc, sub_eq_add_neg, ← add_zero a₀]
      refine ih.add ?_
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine I.mul_mem_right _ ?_
      rw [← SModEq.zero] at h₀ ⊢
      exact (ih.eval f).trans h₀
  have hf'c : ∀ n, IsUnit (f'.eval (c n)) := by
    intro n
    have := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    convert h₁.map (Ideal.Quotient.mk I) using 1
    exact (hc_mod n).eval f'
  have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
    intro n
    induction n
    case zero => simpa only [c, Nat.rec_zero, zero_add, pow_one] using h₀
    case succ n ih =>
      rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg, add_neg_cancel_comm]
      rw [eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two),
        ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
      swap
      ·
        intro i
        rw [zero_mul]
      refine Ideal.add_mem _ ?_ ?_
      ·
        rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one,
          mul_one, mul_neg, mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n),
          mul_one, add_neg_cancel]
        exact Ideal.zero_mem _
      ·
        refine Submodule.sum_mem _ ?_
        simp only [Finset.mem_Ico]
        rintro i ⟨h2i, _⟩
        have aux : n + 2 ≤ i * (n + 1) := by
          trans 2 * (n + 1) <;> nlinarith only [h2i]
        refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
        rw [pow_mul']
        exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
  have cauchy : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal A)] := by
    intro m n hmn
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
      refine ih.add ?_
      symm
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
      simp [add_assoc]
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (cauchy _ _)
  refine ⟨a, ?_, ?_⟩
  ·
    show f.IsRoot a
    suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal A)] by
      exact IsHausdorff.haus' _ this
    intro n; specialize ha n
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at ha ⊢
    refine (ha.symm.eval f).trans ?_
    rw [SModEq.zero]
    exact Ideal.pow_le_pow_right le_self_add (hfcI _)
  ·
    show a - a₀ ∈ I
    specialize ha (0 + 1)
    rw [hc, pow_one, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, sub_eq_add_neg] at ha
    rw [← SModEq.sub_mem, ← add_zero a₀]
    refine ha.symm.trans (SModEq.rfl.add ?_)
    rw [SModEq.zero, Ideal.neg_mem_iff]
    exact Ideal.mul_mem_right _ _ h₀

/--
[Polynomial.addVal_sub_le_addVal_eval_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
private lemma addVal_sub_le_addVal_eval_sub_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {p : A[X]}
-- given
  (a a₀ : A) :
-- imply
  IsDiscreteValuationRing.addVal A (a - a₀) ≤
    IsDiscreteValuationRing.addVal A (p.eval a - p.eval a₀) := by
-- proof
  have h : (X - C a₀) ∣ (p - C (p.eval a₀)) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨q, hq⟩ := h
  have heval : p.eval a - p.eval a₀ = (a - a₀) * q.eval a := by
    have := congr_arg (fun r => r.eval a) hq
    simp only [eval_sub, eval_mul, eval_X, eval_C] at this
    exact this
  rw [heval, addVal_mul]
  exact le_add_right (le_refl _)

/--
[Polynomial.addVal_derivative_eval_eq_of_lt_addVal_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
private lemma addVal_derivative_eval_eq_of_lt_addVal_sub_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {f : A[X]}
  {a a₀ : A}
-- given
  (h_va : IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) < IsDiscreteValuationRing.addVal A (a - a₀)) :
-- imply
  IsDiscreteValuationRing.addVal A (f.derivative.eval a) =
    IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) := by
-- proof
  rw [show f.derivative.eval a =
    f.derivative.eval a₀ + (f.derivative.eval a - f.derivative.eval a₀) by ring]
  apply (addVal A).map_add_eq_of_lt_left
  exact lt_of_lt_of_le h_va (addVal_sub_le_addVal_eval_sub_path a a₀)

/--
[Polynomial.eq_of_isRoot_of_addVal_derivative_lt_addVal_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
private lemma eq_of_isRoot_of_addVal_derivative_lt_addVal_sub_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {f : A[X]}
  {a a' a₀ : A}
-- given
  (h_fa : f.IsRoot a)
  (h_fa' : f.IsRoot a')
  (h_va : addVal A (f.derivative.eval a₀) < addVal A (a - a₀))
  (h_va' : addVal A (f.derivative.eval a₀) < addVal A (a' - a₀)) :
-- imply
  a = a' := by
-- proof
  have htaylor : (X - C a) ∣ (f - C (f.eval a)) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨q1, hq1⟩ := htaylor
  have hq1a : q1.eval a = f.derivative.eval a := by
    have hd : derivative (f - C (f.eval a)) = derivative ((X - C a) * q1) := by
      rw [hq1]
    rw [derivative_sub, derivative_C, sub_zero, derivative_mul] at hd
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero] at hd
    have := congr_arg (fun p => p.eval a) hd
    simp [eval_add, eval_mul, eval_sub, eval_X, eval_C] at this
    exact this.symm
  have h2 : (X - C a) ∣ (q1 - C (f.derivative.eval a)) := by
    rw [dvd_iff_isRoot]
    simp [IsRoot, hq1a]
  obtain ⟨g_taylor, hg⟩ := h2
  have htaylor_eq :
    f = C (f.eval a) + C (f.derivative.eval a) * (X - C a) + g_taylor * (X - C a)² := by
    linear_combination hq1 + (X - C a) * hg
  have heval_a' :
    f.eval a' = f.eval a + f.derivative.eval a * (a' - a) + g_taylor.eval a' * (a' - a)² := by
    have := congr_arg (fun p => p.eval a') htaylor_eq
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X] at this
    exact this
  rw [h_fa, h_fa'] at heval_a'
  simp only [zero_add] at heval_a'
  have factored :
    (a' - a) * (f.derivative.eval a + g_taylor.eval a' * (a' - a)) = 0 := by
    linear_combination -heval_a'
  obtain h | h := mul_eq_zero.mp factored
  · exact eq_of_sub_eq_zero h |>.symm
  ·
    exfalso
    have hva_diff : addVal A (f.derivative.eval a₀) < addVal A (a' - a) := by
      refine lt_of_lt_of_le (lt_min h_va' h_va) ?_
      rw [show a' - a = a' - a₀ + -(a - a₀) by ring]
      refine le_trans ?_ ((addVal A).map_add _ _)
      rw [AddValuation.map_neg]
    have hderiv_eq :
      addVal A (f.derivative.eval a) = addVal A (f.derivative.eval a₀) :=
      addVal_derivative_eval_eq_of_lt_addVal_sub_path (a := a) (a₀ := a₀) h_va
    have heq_neg : f.derivative.eval a = -(g_taylor.eval a' * (a' - a)) :=
      eq_neg_of_add_eq_zero_left h
    have hge :
      addVal A (f.derivative.eval a₀) < addVal A (f.derivative.eval a) := by
      rw [heq_neg, AddValuation.map_neg, addVal_mul]
      exact lt_of_lt_of_le hva_diff (le_add_left (le_refl _))
    rw [hderiv_eq] at hge
    exact lt_irrefl _ hge

/--
[isUnit_one_add_mul_of_mem_maximalIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
private lemma isUnit_one_add_mul_of_mem_maximalIdeal_path
  [CommRing A]
  [IsDomain A]
  [IsDiscreteValuationRing A]
  {c b : A}
-- given
  (h_b : b ∈ IsLocalRing.maximalIdeal A) :
-- imply
  IsUnit (1 + c * b) := by
-- proof
  by_contra h
  have hmem : 1 + c * b ∈ IsLocalRing.maximalIdeal A := by
    rwa [mem_maximalIdeal, mem_nonunits_iff]
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    have := (IsLocalRing.maximalIdeal A).sub_mem hmem (Ideal.mul_mem_left _ c h_b)
    rwa [show 1 + c * b - c * b = 1 by ring] at this
  refine (IsLocalRing.maximalIdeal.isMaximal (R := A)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

/--
[Polynomial.exists_isRoot_of_two_mul_addVal_derivative_lt_addVal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
private lemma exists_isRoot_of_two_mul_addVal_derivative_lt_addVal_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {f : A[X]}
  {a₀ : A}
-- given
  (h_val : 2 * addVal A (f.derivative.eval a₀) < addVal A (f.eval a₀)) :
-- imply
  ∃ a : A,
    f.IsRoot a ∧
    a - a₀ ∈ IsLocalRing.maximalIdeal A ∧
    addVal A (f.derivative.eval a₀) < addVal A (a - a₀) ∧
    addVal A (f.eval a₀) ≤
    addVal A (a - a₀) + 2 * addVal A (f.derivative.eval a₀) ∧
    (∀ a' : A, f.IsRoot a' →
    addVal A (f.derivative.eval a₀) < addVal A (a' - a₀) → a' = a) ∧
    addVal A (f.derivative.eval a) = addVal A (f.derivative.eval a₀) := by
-- proof
  have hf'ne : f.derivative.eval a₀ ≠ 0 := by
    intro h
    rw [h, addVal_eq_top_iff.mpr rfl] at h_val
    simp at h_val
  set d := f.derivative.eval a₀ with hd_def
  have hdvd : d² ∣ f.eval a₀ := by
    rw [sq, ← addVal_le_iff_dvd, addVal_mul]
    exact le_of_lt (by rwa [two_mul] at h_val)
  obtain ⟨q₀, hq₀⟩ := hdvd
  have hq₀_mem : q₀ ∈ IsLocalRing.maximalIdeal A := by
    obtain hq0 | _ := Classical.em (q₀ = 0)
    ·
      rw [hq0]
      exact Ideal.zero_mem _
    ·
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hqu
      rw [hq₀, sq, addVal_mul, addVal_mul, addVal_eq_zero_iff.mpr hqu,
        add_zero] at h_val
      rw [show 2 * addVal A d = addVal A d + addVal A d from two_mul _] at h_val
      exact lt_irrefl _ h_val
  have h1 : (X - C a₀) ∣ (f - C (f.eval a₀)) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨q1, hq1⟩ := h1
  have hq1a : q1.eval a₀ = d := by
    have hderiv : derivative (f - C (f.eval a₀)) =
      derivative ((X - C a₀) * q1) := by
      rw [hq1]
    rw [derivative_sub, derivative_C, sub_zero, derivative_mul] at hderiv
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero] at hderiv
    have := congr_arg (fun p => p.eval a₀) hderiv
    simp [eval_add, eval_mul, eval_sub, eval_X, eval_C] at this
    exact this.symm
  have h2 : (X - C a₀) ∣ (q1 - C d) := by
    rw [dvd_iff_isRoot]
    simp [IsRoot, hq1a]
  obtain ⟨g, hg⟩ := h2
  have htaylor : f = C (f.eval a₀) + C d * (X - C a₀) + g * (X - C a₀)² := by
    linear_combination hq1 + (X - C a₀) * hg
  set H := C q₀ + X + g.comp (C a₀ + C d * X) * X² with hH_def
  have hH0 : H.eval 0 ∈ IsLocalRing.maximalIdeal A := by
    simp only [hH_def, eval_add, eval_mul, eval_comp, eval_pow, eval_C, eval_X]
    simpa using hq₀_mem
  have hH'0 : IsUnit (H.derivative.eval 0) := by
    have : H.derivative.eval 0 = 1 := by
      simp [hH_def, derivative_add, derivative_C, derivative_X, derivative_mul,
        derivative_comp, derivative_pow, eval_add, eval_mul, eval_comp, eval_pow,
        eval_C, eval_X]
    simp [this]
  obtain ⟨b, hHb, hb_mem⟩ :=
    exists_isRoot_sub_mem_maximalIdeal_of_isUnit_derivative_path (a₀ := 0) hH0 hH'0
  rw [sub_zero] at hb_mem
  have hkey : d² * H.eval b = f.eval (a₀ + d * b) := by
    have heval : ∀ x, f.eval x =
      f.eval a₀ + d * (x - a₀) + g.eval x * (x - a₀)² := by
      intro x
      have := congr_arg (fun p => p.eval x) htaylor
      simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X] at this
      exact this
    specialize heval (a₀ + d * b)
    simp only [hH_def, eval_add, eval_mul, eval_comp, eval_pow, eval_C,
      eval_X] at heval ⊢
    rw [heval, hq₀]
    ring
  have hroot : f.IsRoot (a₀ + d * b) := by
    change f.eval (a₀ + d * b) = 0
    rw [← hkey, hHb, mul_zero]
  have hmem : a₀ + d * b - a₀ ∈ IsLocalRing.maximalIdeal A := by
    simp only [add_sub_cancel_left]
    exact Ideal.mul_mem_left _ d hb_mem
  have hHb_elem : q₀ + b + g.eval (a₀ + d * b) * b² = 0 := by
    have := hHb
    unfold Polynomial.IsRoot at this
    simp only [hH_def, eval_add, eval_mul, eval_comp, eval_pow, eval_C, eval_X] at this
    exact this
  have hfact : b * (1 + g.eval (a₀ + d * b) * b) = -q₀ := by
    linear_combination hHb_elem
  have hu : IsUnit (1 + g.eval (a₀ + d * b) * b) :=
    isUnit_one_add_mul_of_mem_maximalIdeal_path hb_mem
  have hvb : addVal A b = addVal A q₀ := by
    have hv : addVal A (b * (1 + g.eval (a₀ + d * b) * b)) =
      addVal A (-q₀) := by
      rw [hfact]
    rw [addVal_mul, AddValuation.map_neg] at hv
    rwa [addVal_eq_zero_iff.mpr hu, add_zero] at hv
  have hbound : addVal A (f.eval a₀) ≤
    addVal A (a₀ + d * b - a₀) + 2 * addVal A d := by
    simp only [add_sub_cancel_left]
    rw [hq₀]
    have hlhs : addVal A (d * b) = addVal A d + addVal A b := addVal_mul
    have hrhs : addVal A (d² * q₀) =
      addVal A d + addVal A d + addVal A q₀ := by
      rw [sq, addVal_mul, addVal_mul]
    rw [hlhs, hvb, hrhs, two_mul]
    calc
      _ = addVal A d + addVal A d + addVal A q₀ + addVal A d := by ring
      _ ≥ addVal A d + addVal A d + addVal A q₀ := le_add_right (le_refl _)
  have hva_gt : addVal A d < addVal A (a₀ + d * b - a₀) := by
    simp only [add_sub_cancel_left, addVal_mul]
    exact main hf'ne
      hb_mem
  set a := a₀ + d * b with ha_def
  refine ⟨a, hroot, hmem, hva_gt, hbound, ?_, ?_⟩
  ·
    intro a' hroot' hva'
    exact (eq_of_isRoot_of_addVal_derivative_lt_addVal_sub_path (a := a) (a' := a') (a₀ := a₀) hroot hroot'
      hva_gt hva').symm
  · exact addVal_derivative_eval_eq_of_lt_addVal_sub_path (a := a) (a₀ := a₀) hva_gt

/--
[addVal_lt_addVal_add_of_mem_maximalIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
public abbrev IsDiscreteValuationRing.addVal_lt_addVal_add_of_mem_maximalIdeal
  [CommRing A]
  [IsDomain A]
  [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {d q : A}
  (hd : d ≠ 0)
  (hq : q ∈ IsLocalRing.maximalIdeal A) :
  addVal A d < addVal A d + addVal A q :=
  main hd hq

/--
[Polynomial.exists_isRoot_sub_mem_maximalIdeal_of_isUnit_derivative](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
public abbrev Polynomial.exists_isRoot_sub_mem_maximalIdeal_of_isUnit_derivative
  [CommRing A]
  [IsDomain A]
  [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {f : A[X]}
  (a₀ : A)
  (h₁ : f.eval a₀ ∈ IsLocalRing.maximalIdeal A)
  (h₂ : IsUnit (f.derivative.eval a₀)) :
  ∃ a : A, f.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal A :=
  exists_isRoot_sub_mem_maximalIdeal_of_isUnit_derivative_path (a₀ := a₀) h₁ h₂

/--
[Polynomial.addVal_sub_le_addVal_eval_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
public abbrev Polynomial.addVal_sub_le_addVal_eval_sub
  [CommRing A]
  [IsDomain A]
  [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {p : A[X]}
  (a a₀ : A) :
  IsDiscreteValuationRing.addVal A (a - a₀) ≤
    IsDiscreteValuationRing.addVal A (p.eval a - p.eval a₀) :=
  addVal_sub_le_addVal_eval_sub_path a a₀

/--
[Polynomial.addVal_derivative_eval_eq_of_lt_addVal_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
public abbrev Polynomial.addVal_derivative_eval_eq_of_lt_addVal_sub
  [CommRing A]
  [IsDomain A]
  [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {f : A[X]}
  (a a₀ : A)
  (hva : IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) <
    IsDiscreteValuationRing.addVal A (a - a₀)) :
  IsDiscreteValuationRing.addVal A (f.derivative.eval a) =
    IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) :=
  addVal_derivative_eval_eq_of_lt_addVal_sub_path (a := a) (a₀ := a₀) hva

/--
[Polynomial.eq_of_isRoot_of_addVal_derivative_lt_addVal_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
public abbrev Polynomial.eq_of_isRoot_of_addVal_derivative_lt_addVal_sub
  [CommRing A]
  [IsDomain A]
  [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {f : A[X]}
  (a a' a₀ : A)
  (hfa : f.IsRoot a)
  (hfa' : f.IsRoot a')
  (hva : IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) <
    IsDiscreteValuationRing.addVal A (a - a₀))
  (hva' : IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) <
    IsDiscreteValuationRing.addVal A (a' - a₀)) :
  a = a' :=
  eq_of_isRoot_of_addVal_derivative_lt_addVal_sub_path (a := a) (a' := a') (a₀ := a₀) hfa hfa' hva hva'

/--
[isUnit_one_add_mul_of_mem_maximalIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
public abbrev IsDiscreteValuationRing.isUnit_one_add_mul_of_mem_maximalIdeal
  [CommRing A]
  [IsDomain A]
  [IsDiscreteValuationRing A]
  {c b : A}
  (hb : b ∈ IsLocalRing.maximalIdeal A) :
  IsUnit (1 + c * b) :=
  isUnit_one_add_mul_of_mem_maximalIdeal_path hb

/--
[Polynomial.exists_isRoot_of_two_mul_addVal_derivative_lt_addVal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DiscreteValuationRing/Hensel.lean)
-/
public abbrev Polynomial.exists_isRoot_of_two_mul_addVal_derivative_lt_addVal
  [CommRing A]
  [IsDomain A]
  [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {f : A[X]}
  (a₀ : A)
  (hval : 2 * IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) <
    IsDiscreteValuationRing.addVal A (f.eval a₀)) :
  ∃ a : A,
    f.IsRoot a ∧
    a - a₀ ∈ IsLocalRing.maximalIdeal A ∧
    IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) <
    IsDiscreteValuationRing.addVal A (a - a₀) ∧
    IsDiscreteValuationRing.addVal A (f.eval a₀) ≤
    IsDiscreteValuationRing.addVal A (a - a₀) +
    2 * IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) ∧
    (∀ a' : A, f.IsRoot a' →
    IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) <
    IsDiscreteValuationRing.addVal A (a' - a₀) → a' = a) ∧
    IsDiscreteValuationRing.addVal A (f.derivative.eval a) =
    IsDiscreteValuationRing.addVal A (f.derivative.eval a₀) :=
  exists_isRoot_of_two_mul_addVal_derivative_lt_addVal_path (a₀ := a₀) hval


-- created on 2026-10-20
-- updated on 2026-12-21

