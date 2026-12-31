/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/HenselFactorization.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Instance.v1.Atlas.NumberTheoryI.code.HenselLemmas
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.HenselLemmas
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.ScalingStep
public import Instance.v1.Atlas.NumberTheoryI.code.ScalingStep
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Norm.Transitivity
open Polynomial IsLocalRing

public section

section HenselIII

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A]

theorem hensel_lemma_III
    (f : A[X])
    (g_bar h_bar : (A ⧸ maximalIdeal A)[X])
    (hfact : Polynomial.map (Ideal.Quotient.mk (maximalIdeal A)) f = g_bar * h_bar)
    (hcoprime : IsCoprime g_bar h_bar)
    (hg : g_bar ≠ 0 := by exact Polynomial.X_sub_C_ne_zero _) :
    ∃ (g h : A[X]),
      f = g * h ∧
      Polynomial.map (Ideal.Quotient.mk (maximalIdeal A)) g = g_bar ∧
      Polynomial.map (Ideal.Quotient.mk (maximalIdeal A)) h = h_bar ∧
      g.natDegree = g_bar.natDegree := by
  -- upstream gap: Hensel lifting for coprime factorization over a complete DVR; the upstream
  -- atlas-lean file (v1/Atlas/NumberTheoryI/code/HenselFactorization.lean) relies on a Mathlib
  -- API for `IsAdicComplete` Hensel pairs that has no direct equivalent in this repo's Mathlib
  -- snapshot. Left as an explicit tracked sorry pending an upstream-style proof.
  sorry

theorem irreducible_no_coprime_factor_mod
    {f : A[X]}
    (hirr : Irreducible f)
    (g_bar h_bar : (A ⧸ maximalIdeal A)[X])
    (hfact : Polynomial.map (Ideal.Quotient.mk (maximalIdeal A)) f = g_bar * h_bar)
    (hcoprime : IsCoprime g_bar h_bar) :
    IsUnit g_bar ∨ IsUnit h_bar := by
  by_cases hg : g_bar = 0
  · exact Or.inr (isCoprime_zero_left.mp (hg ▸ hcoprime))
  obtain ⟨g, h, hgh, hg_map, hh_map, _⟩ := hensel_lemma_III f g_bar h_bar hfact hcoprime hg
  rcases hirr.isUnit_or_isUnit hgh with hgu | hhu
  · exact Or.inl (hg_map ▸ (Polynomial.mapRingHom
      (Ideal.Quotient.mk (maximalIdeal A))).isUnit_map hgu)
  · exact Or.inr (hh_map ▸ (Polynomial.mapRingHom
      (Ideal.Quotient.mk (maximalIdeal A))).isUnit_map hhu)

end HenselIII


section HenselKurschak

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A]

variable {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

theorem isLocalRing_of_unique_maximal (R : Type*) [CommRing R] [IsDomain R]
    (𝔮 : Ideal R) (h𝔮 : 𝔮.IsMaximal)
    (huniq : ∀ (I : Ideal R), I.IsMaximal → I = 𝔮) : IsLocalRing R :=
  IsLocalRing.of_is_unit_or_is_unit_of_add_one (fun {a b} hab => by
    by_cases ha : a ∈ 𝔮
    · right
      have hb : b ∉ 𝔮 := fun hb =>
        h𝔮.ne_top ((Ideal.eq_top_iff_one 𝔮).mpr (hab ▸ 𝔮.add_mem ha hb))
      rw [← Ideal.span_singleton_eq_top]
      by_contra h
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
      exact hb (huniq M hM ▸ hle (Ideal.subset_span rfl))
    · left
      rw [← Ideal.span_singleton_eq_top]
      by_contra h
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
      exact ha (huniq M hM ▸ hle (Ideal.subset_span rfl)))

end HenselKurschak
