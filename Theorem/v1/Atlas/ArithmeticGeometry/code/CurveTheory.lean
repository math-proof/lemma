/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/CurveTheory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.MorphismsCurves
public import Abbrev.v1.Atlas.ArithmeticGeometry.code.RegularLocalRings
public import Lemma.Scheme.Atlas.v1.ArithmeticGeometry.code.RegularLocalRings
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory
public import Structure.ArithmeticGeometry.MorphismToProj.RationalMapToProj.ExtendsMorphismToRationalMap

public section

noncomputable section

open Module IsDiscreteValuationRing

namespace ArithmeticGeometry

section DVRNormalization

theorem dvr_isInteger_or_isInteger_v1
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {x : K} :
    IsLocalization.IsInteger R x ∨ IsLocalization.IsInteger R x⁻¹ := by
  haveI : ValuationRing R := of_isDiscreteValuationRing R
  exact ValuationRing.isInteger_or_isInteger R x

theorem dvr_exists_normalizer_v1
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {n : ℕ} {f : Fin (n + 1) → K}
    (hne : ∃ i, f i ≠ 0) :
    ∃ j, f j ≠ 0 ∧ (∀ i, IsLocalization.IsInteger R (f i * (f j)⁻¹)) := by
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, hi, fun j => ?_⟩
    have : j = i := Fin.ext (by omega)
    subst this; rw [mul_inv_cancel₀ hi]; exact ⟨1, map_one _⟩
  | succ n ih =>
    by_cases hlast : f (Fin.last (n + 1)) = 0
    · have hne' : ∃ i : Fin (n + 1), (f ∘ Fin.castSucc) i ≠ 0 := by
        obtain ⟨i, hi⟩ := hne
        have hil : i ≠ Fin.last (n + 1) := fun h => hi (h ▸ hlast)
        exact ⟨i.castPred hil, by simp [Function.comp, Fin.castSucc_castPred i hil]; exact hi⟩
      obtain ⟨j, hj_ne, hj_int⟩ := ih (f := f ∘ Fin.castSucc) hne'
      simp only [Function.comp_apply] at hj_ne hj_int
      refine ⟨Fin.castSucc j, hj_ne, fun i => ?_⟩
      by_cases hi : i = Fin.last (n + 1)
      · rw [hi, hlast, zero_mul]; exact ⟨0, map_zero _⟩
      · rw [(Fin.castSucc_castPred i hi).symm]; exact hj_int _
    · by_cases hne' : ∃ i : Fin (n + 1), (f ∘ Fin.castSucc) i ≠ 0
      · obtain ⟨j, hj_ne, hj_int⟩ := ih (f := f ∘ Fin.castSucc) hne'
        simp only [Function.comp_apply] at hj_ne hj_int
        rcases dvr_isInteger_or_isInteger_v1 (R := R)
          (x := f (Fin.last (n + 1)) * (f (Fin.castSucc j))⁻¹) with h | h
        · refine ⟨Fin.castSucc j, hj_ne, fun i => ?_⟩
          by_cases hi : i = Fin.last (n + 1)
          · rw [hi]; exact h
          · rw [(Fin.castSucc_castPred i hi).symm]; exact hj_int _
        · rw [mul_inv_rev, inv_inv] at h
          refine ⟨Fin.last (n + 1), hlast, fun i => ?_⟩
          by_cases hi : i = Fin.last (n + 1)
          · rw [hi, mul_inv_cancel₀ hlast]; exact ⟨1, map_one _⟩
          · rw [(Fin.castSucc_castPred i hi).symm]
            have hk := hj_int (i.castPred hi)
            have : f ((i.castPred hi).castSucc) * (f (Fin.last (n + 1)))⁻¹ =
              (f ((i.castPred hi).castSucc) * (f (Fin.castSucc j))⁻¹) *
              (f (Fin.castSucc j) * (f (Fin.last (n + 1)))⁻¹) := by
              rw [mul_assoc, ← mul_assoc (f (Fin.castSucc j))⁻¹,
                inv_mul_cancel₀ hj_ne, one_mul]
            rw [this]
            exact IsLocalization.isInteger_mul hk h
      · push Not at hne'
        simp only [Function.comp_apply] at hne'
        refine ⟨Fin.last (n + 1), hlast, fun i => ?_⟩
        by_cases hi : i = Fin.last (n + 1)
        · rw [hi, mul_inv_cancel₀ hlast]; exact ⟨1, map_one _⟩
        · rw [(Fin.castSucc_castPred i hi).symm, hne', zero_mul]; exact ⟨0, map_zero _⟩

theorem RationalMapToProj.isRegularAt_of_isDVR_v1
    {K : Type*} [Field K]
    {n : ℕ} {φ : RationalMapToProj K n}
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R K] [IsFractionRing R K] :
    φ.IsRegularAt R :=
  dvr_exists_normalizer_v1 (f := φ.coords) φ.coords_ne_zero

theorem SmoothProjectiveCurve.rational_map_is_morphism
    {K : Type*} [Field K]
    {P : Type*}
    {n : ℕ}
    (φ : RationalMapToProj K n)
    (R : P → Type*)
    [∀ p, CommRing (R p)]
    [∀ p, IsDomain (R p)]
    [∀ p, IsDiscreteValuationRing (R p)]
    [∀ p, Algebra (R p) K]
    [∀ p, IsFractionRing (R p) K] :
    φ.ExtendsMorphism R :=
  fun p => RationalMapToProj.isRegularAt_of_isDVR_v1 (φ := φ) (R := R p)

end DVRNormalization
end ArithmeticGeometry
end
