module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.Valuation.DiscreteValuationBook
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Polynomial
set_option maxHeartbeats 800000


/--
[TopologicalGroupProp.of_isTopologicalGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma main
  [TopologicalSpace G]
  [Group G]
  [IsTopologicalGroup G] :
-- imply
  TopologicalGroupProp G :=
-- proof
  ⟨continuous_mul, continuous_inv⟩

/--
[TopologicalGroupProp.toIsTopologicalGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma toIsTopologicalGroup_path
  [TopologicalSpace G]
  [Group G]
-- given
  (h : TopologicalGroupProp G) :
-- imply
  IsTopologicalGroup G :=
-- proof
  { continuous_mul := h.mul_continuous
    continuous_inv := h.inv_continuous }

/--
[valuationRing_isOpen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma valuationRing_isOpen_path
  [Field K]
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsOpen (hv.v.valuationSubring : Set K) :=
-- proof
  Valued.isOpen_valuationSubring K

/--
[valuationRing_isClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma valuationRing_isClosed_path
  [Field K]
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClosed (hv.v.valuationSubring : Set K) :=
-- proof
  Valued.isClosed_valuationSubring K

/--
[valuationRing_isClopen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma valuationRing_isClopen_path
  [Field K]
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClopen (hv.v.valuationSubring : Set K) :=
-- proof
  ⟨valuationRing_isClosed_path (K := K), valuationRing_isOpen_path (K := K)⟩

/--
[maximalIdeal_isOpen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma maximalIdeal_isOpen_path
  [Field K]
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsOpen {x : K | hv.v.restrict x < (1 : hv.v.ValueGroup₀)} :=
-- proof
  Valued.isOpen_ball (R := K) (r := (1 : hv.v.ValueGroup₀))

/--
[maximalIdeal_isClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma maximalIdeal_isClosed_path
  [Field K]
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClosed {x : K | hv.v.restrict x < (1 : hv.v.ValueGroup₀)} :=
-- proof
  Valued.isClosed_ball (R := K) (r := (1 : hv.v.ValueGroup₀))

/--
[maximalIdeal_isClopen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma maximalIdeal_isClopen_path
  [Field K]
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClopen {x : K | hv.v.restrict x < (1 : hv.v.ValueGroup₀)} :=
-- proof
  ⟨maximalIdeal_isClosed_path (K := K), maximalIdeal_isOpen_path (K := K)⟩

/--
[valuationUnits_isOpen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma valuationUnits_isOpen_path
  [Field K]
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsOpen {x : K | hv.v.restrict x = (1 : hv.v.ValueGroup₀)} :=
-- proof
  Valued.isOpen_sphere (R := K) one_ne_zero

/--
[valuationUnits_isClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma valuationUnits_isClosed_path
  [Field K]
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClosed {x : K | hv.v.restrict x = (1 : hv.v.ValueGroup₀)} :=
-- proof
  Valued.isClosed_sphere (R := K) (r := (1 : hv.v.ValueGroup₀))

/--
[valuationUnits_isClopen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma valuationUnits_isClopen_path
  [Field K]
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClopen {x : K | hv.v.restrict x = (1 : hv.v.ValueGroup₀)} :=
-- proof
  ⟨valuationUnits_isClosed_path (K := K), valuationUnits_isOpen_path (K := K)⟩

/--
[hensel_nonmonic_adic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma hensel_nonmonic_adic_path
  [CommRing R]
  {I : Ideal R} [IsAdicComplete I R]
  {f : R[X]}
  {a₀ : R}
-- given
  (h₀ : f.eval a₀ ∈ I)
  (h₁ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
-- imply
  ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I := by
-- proof
  classical
  let f' := derivative f
  let c (n : ℕ) : R := Nat.recOn n a₀ fun _ b => b - f.eval b * Ring.inverse (f'.eval b)
  have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * Ring.inverse (f'.eval (c n)) := by
    intro n; simp only [c]
  have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
    intro n
    induction n with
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
    convert h₁ using 1
    exact SModEq.def.mp ((hc_mod n).eval _)
  have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simpa only [c, newtonSeq, Nat.rec_zero, zero_add, pow_one] using h₀
    | succ n ih =>
      rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg,
        add_neg_cancel_comm]
      rw [eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two), ←
        Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
      swap
      ·
        intro i
        rw [zero_mul]
      refine Ideal.add_mem _ ?_ ?_
      ·
        rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
          mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n), mul_one, add_neg_cancel]
        exact Ideal.zero_mem _
      ·
        refine Submodule.sum_mem _ ?_
        simp only [Finset.mem_Ico]
        rintro i ⟨h2i, _⟩
        have aux : n + 2 ≤ i * (n + 1) := by trans 2 * (n + 1) <;> nlinarith only [h2i]
        refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
        rw [pow_mul']
        exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
  have cauchy : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
    intro m n hmn
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp [SModEq.refl]
    | succ k ih =>
      rw [← Nat.add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
      refine ih.add ?_
      symm
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
      rw [Nat.add_assoc]
      apply le_self_add
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (cauchy _ _)
  refine ⟨a, ?_, ?_⟩
  ·
    show f.IsRoot a
    suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal R)] from IsHausdorff.haus' _ this
    intro n
    specialize ha n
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
[hensel_nonmonic_adic_newton](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DiscreteValuationBook.lean)
-/
@[path]
private lemma hensel_nonmonic_adic_newton_path
  [CommRing R]
  {I : Ideal R} [IsAdicComplete I R]
  {f : R[X]}
  {a₀ : R}
-- given
  (h₀ : f.eval a₀ ∈ I)
  (h₁ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
-- imply
  ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I ∧ (∀ n, newtonSeq f a₀ n ≡ a [SMOD (I ^ n • ⊤ : Ideal R)]) ∧ (∀ n, f.eval (newtonSeq f a₀ n) ∈ I ^ (n + 1)) ∧ (∀ n, IsUnit ((Polynomial.derivative f).eval (newtonSeq f a₀ n))) := by
-- proof
  classical
  set c := newtonSeq f a₀ with hc_def
  have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * Ring.inverse ((derivative f).eval (c n)) := by
    intro n; simp only [c, newtonSeq]
  have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hc, sub_eq_add_neg, ← add_zero a₀]
      refine ih.add ?_
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine I.mul_mem_right _ ?_
      rw [← SModEq.zero] at h₀ ⊢
      exact (ih.eval f).trans h₀
  have hf'c : ∀ n, IsUnit ((derivative f).eval (c n)) := by
    intro n
    have := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    convert h₁ using 1
    exact SModEq.def.mp ((hc_mod n).eval _)
  have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simpa only [c, newtonSeq, Nat.rec_zero, zero_add, pow_one] using h₀
    | succ n ih =>
      rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg,
        add_neg_cancel_comm]
      rw [eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two), ←
        Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
      swap
      ·
        intro i
        rw [zero_mul]
      refine Ideal.add_mem _ ?_ ?_
      ·
        rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
          mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n), mul_one, add_neg_cancel]
        exact Ideal.zero_mem _
      ·
        refine Submodule.sum_mem _ ?_
        simp only [Finset.mem_Ico]
        rintro i ⟨h2i, _⟩
        have aux : n + 2 ≤ i * (n + 1) := by trans 2 * (n + 1) <;> nlinarith only [h2i]
        refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
        rw [pow_mul']
        exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
  have cauchy : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
    intro m n hmn
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp [SModEq.refl]
    | succ k ih =>
      rw [← Nat.add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
      refine ih.add ?_
      symm
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
      rw [Nat.add_assoc]
      apply le_self_add
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (cauchy _ _)
  refine ⟨a, ?_, ?_, ha, hfcI, hf'c⟩
  ·
    show f.IsRoot a
    suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal R)] from IsHausdorff.haus' _ this
    intro n
    specialize ha n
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


public abbrev TopologicalGroupProp.of_isTopologicalGroup
  {G : Type*}
  [TopologicalSpace G]
  [Group G]
  [IsTopologicalGroup G] :
-- imply
  TopologicalGroupProp G :=
-- proof
  main

public abbrev TopologicalGroupProp.toIsTopologicalGroup
  {G : Type*}
  [TopologicalSpace G]
  [Group G]
-- given
  (h : TopologicalGroupProp G) :
-- imply
  IsTopologicalGroup G :=
-- proof
  toIsTopologicalGroup_path h

public abbrev valuationRing_isOpen
  (K : Type*)
  [Field K]
  {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsOpen (hv.v.valuationSubring : Set K) :=
-- proof
  valuationRing_isOpen_path (K := K)

public abbrev valuationRing_isClosed
  (K : Type*)
  [Field K]
  {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClosed (hv.v.valuationSubring : Set K) :=
-- proof
  valuationRing_isClosed_path (K := K)

public abbrev valuationRing_isClopen
  (K : Type*)
  [Field K]
  {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClopen (hv.v.valuationSubring : Set K) :=
-- proof
  valuationRing_isClopen_path (K := K)

public abbrev maximalIdeal_isOpen
  (K : Type*)
  [Field K]
  {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsOpen {x : K | hv.v.restrict x < (1 : hv.v.ValueGroup₀)} :=
-- proof
  maximalIdeal_isOpen_path (K := K)

public abbrev maximalIdeal_isClosed
  (K : Type*)
  [Field K]
  {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClosed {x : K | hv.v.restrict x < (1 : hv.v.ValueGroup₀)} :=
-- proof
  maximalIdeal_isClosed_path (K := K)

public abbrev maximalIdeal_isClopen
  (K : Type*)
  [Field K]
  {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClopen {x : K | hv.v.restrict x < (1 : hv.v.ValueGroup₀)} :=
-- proof
  maximalIdeal_isClopen_path (K := K)

public abbrev valuationUnits_isOpen
  (K : Type*)
  [Field K]
  {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsOpen {x : K | hv.v.restrict x = (1 : hv.v.ValueGroup₀)} :=
-- proof
  valuationUnits_isOpen_path (K := K)

public abbrev valuationUnits_isClosed
  (K : Type*)
  [Field K]
  {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClosed {x : K | hv.v.restrict x = (1 : hv.v.ValueGroup₀)} :=
-- proof
  valuationUnits_isClosed_path (K := K)

public abbrev valuationUnits_isClopen
  (K : Type*)
  [Field K]
  {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀] :
-- imply
  IsClopen {x : K | hv.v.restrict x = (1 : hv.v.ValueGroup₀)} :=
-- proof
  valuationUnits_isClopen_path (K := K)

public abbrev hensel_nonmonic_adic
  {R : Type*}
  [CommRing R]
  {I : Ideal R}
  [IsAdicComplete I R]
  {f : R[X]}
  {a₀ : R}
-- given
  (h₁ : f.eval a₀ ∈ I)
  (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
-- imply
  ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I :=
-- proof
  hensel_nonmonic_adic_path h₁ h₂

public abbrev hensel_nonmonic_adic_newton
  {R : Type*}
  [CommRing R]
  {I : Ideal R}
  [IsAdicComplete I R]
  {f : R[X]}
  {a₀ : R}
-- given
  (h₁ : f.eval a₀ ∈ I)
  (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
-- imply
  ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I ∧ (∀ n, newtonSeq f a₀ n ≡ a [SMOD (I ^ n • ⊤ : Ideal R)]) ∧ (∀ n, f.eval (newtonSeq f a₀ n) ∈ I ^ (n + 1)) ∧ (∀ n, IsUnit ((Polynomial.derivative f).eval (newtonSeq f a₀ n))) :=
-- proof
  hensel_nonmonic_adic_newton_path h₁ h₂


-- created on 2026-10-24
-- updated on 2026-12-18
