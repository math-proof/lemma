module
public import Mathlib
public import Lemma.Scheme.Atlas.v1.AlgebraicGeometryI.code.FiniteMorphismDimension
open Ideal MvPolynomial Order Scheme


/--
[ringKrullDim_eq_of_finite_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionResults.lean)
-/
public abbrev ringKrullDim_eq_of_finite_injective
  {R S : Type*}
  [CommRing R]
  [CommRing S]
  {φ : R →+* S}
-- given
  (hfin : letI := φ.toAlgebra; Module.Finite R S)
  (hinj : Function.Injective φ) :
-- imply
  ringKrullDim S = ringKrullDim R := by
-- proof
  exact @FiniteMorphismDimension.ringKrullDim_eq_of_injective_finite R S _ _ φ.toAlgebra hfin hinj

/--
[mvPolynomial_Fin_maximal_height_eq_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionResults.lean)
-/
public abbrev mvPolynomial_Fin_maximal_height_eq_dim
  {k : Type*}
  [Field k]
  {n : ℕ}
  {m : Ideal (MvPolynomial (Fin n) k)}
  [m.IsMaximal] :
-- imply
  (m.height : WithBot ℕ∞) = ringKrullDim (MvPolynomial (Fin n) k) := by
-- proof
  induction n with
  | zero =>
    let e := (isEmptyAlgEquiv k (Fin 0)).toRingEquiv
    have hm : (m.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hbot : m.map e = ⊥ := by
      obtain h | h := (m.map e).eq_bot_or_top
      · exact h
      · exact absurd h hm.ne_top
    rw [← e.height_map m, hbot, Ideal.height_bot]
    simp [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_field]
  | succ n ih =>
    let e := (finSuccEquiv k n).toRingEquiv
    let m' := m.map e
    have hm' : m'.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hcomap : (m'.comap Polynomial.C).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing m'
    have hlo : m'.LiesOver (m'.comap Polynomial.C) := ⟨rfl⟩
    have hih := @ih (m'.comap Polynomial.C) hcomap
    rw [← e.height_map m, @Polynomial.height_eq_height_add_one _ _ _
      (m'.comap Polynomial.C) m' hm' hlo,
      WithBot.coe_add, WithBot.coe_one, hih,
      ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing]

/--
[ringKrullDim_mvPolynomial_quotient_non_constant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionResults.lean)
-/
public abbrev ringKrullDim_mvPolynomial_quotient_non_constant
  {k : Type*}
  [Field k]
  {n : ℕ}
  {f : MvPolynomial (Fin n) k}
-- given
  (hn : n ≥ 1)
  (hf : f ∉ Set.range (MvPolynomial.C : k →+* MvPolynomial (Fin n) k)) :
-- imply
  ringKrullDim (MvPolynomial (Fin n) k ⧸ Ideal.span {f}) = ↑(n - 1 : ℕ) := by
-- proof
  have hnu : ¬ IsUnit f := by
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
    push Not
    intro r _ h; exact hf ⟨r, h.symm⟩
  have hne : f ≠ 0 := by
    intro h; exact hf ⟨0, by rw [h, map_zero]⟩
  have hnzd : f ∈ nonZeroDivisors (MvPolynomial (Fin n) k) :=
    mem_nonZeroDivisors_of_ne_zero hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top hnu)
  have hht := @mvPolynomial_Fin_maximal_height_eq_dim k _ n m hm
  have key := Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    hnzd hht (hle (Ideal.mem_span_singleton_self f))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add] at key
  have hfin : ENat.card (Fin n) = n := by simp
  rw [hfin] at key
  set d := ringKrullDim (MvPolynomial (Fin n) k ⧸ Ideal.span {f}) with hd_def
  have hd_ne_bot : d ≠ ⊥ := by
    intro h; rw [h] at key; exact absurd key (by simp [WithBot.bot_add])
  obtain ⟨d', hd'⟩ := WithBot.ne_bot_iff_exists.mp hd_ne_bot
  rw [← hd'] at key ⊢
  rw [show (↑d' + 1 : WithBot ℕ∞) = ↑(d' + 1) from rfl] at key
  have h2 := WithBot.coe_injective key
  congr 1
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, Nat.cast_succ] at h2 ⊢
  exact WithTop.add_right_cancel WithTop.one_ne_top h2

/--
[ringKrullDim_eq_of_finite_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionResults.lean)
-/
@[path]
private lemma ringKrullDim_eq_of_finite_injective_path
  [CommRing B]
  [CommRing A]
  {φ : B →+* A}
-- given
  (h : letI := φ.toAlgebra; Module.Finite B A)
  (h₀ : Function.Injective φ) :
-- imply
  ringKrullDim A = ringKrullDim B :=
-- proof
  ringKrullDim_eq_of_finite_injective h h₀

/--
[mvPolynomial_Fin_maximal_height_eq_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionResults.lean)
-/
@[path]
private lemma main
  [Field k]
  {n : ℕ} {m : Ideal (MvPolynomial (Fin n) k)} [m.IsMaximal] :
-- imply
  (m.height : WithBot ℕ∞) = ringKrullDim (MvPolynomial (Fin n) k) :=
-- proof
  mvPolynomial_Fin_maximal_height_eq_dim

/--
[ringKrullDim_mvPolynomial_quotient_non_constant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec5DimensionResults.lean)
-/
@[path]
private lemma ringKrullDim_mvPolynomial_quotient_non_constant_path
  [Field k]
  {n : ℕ}
  {f : MvPolynomial (Fin n) k}
-- given
  (h : n ≥ 1)
  (h₀ : f ∉ Set.range (MvPolynomial.C : k →+* MvPolynomial (Fin n) k)) :
-- imply
  ringKrullDim (MvPolynomial (Fin n) k ⧸ Ideal.span {f}) = ↑(n - 1 : ℕ) :=
-- proof
  ringKrullDim_mvPolynomial_quotient_non_constant h h₀


-- created on 2026-10-23
-- updated on 2026-12-17
