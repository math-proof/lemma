/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter3/DedekindProperties.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

open Ideal
open scoped nonZeroDivisors


namespace DedekindDomainEquiv

variable (A : Type*) [CommRing A] [IsDomain A]

def CondIntegrallyClosed : Prop := IsDedekindDomain A

/-- `A` is Noetherian and every localization at a nonzero prime ideal is a discrete
valuation ring. -/
def CondDvrLocalizations : Prop :=
  IsNoetherianRing A ∧ ∀ (P : Ideal A), P ≠ ⊥ → ∀ _ : P.IsPrime,
    IsDiscreteValuationRing (Localization.AtPrime P)

/-- Every nonzero fractional ideal of `A` has an inverse. -/
def CondInvertibleIdeals : Prop :=
  ∀ I ≠ (⊥ : FractionalIdeal A⁰ (FractionRing A)), I * I⁻¹ = 1

def CondPrimeFactorization : Prop :=
  ∀ (I : Ideal A), I ≠ ⊥ → ∃ (s : Multiset (Ideal A)), (∀ p ∈ s, Prime p) ∧ s.prod = I

def CondContainIsDivide : Prop :=
  IsNoetherianRing A ∧ ∀ (I J : Ideal A), I ∣ J ↔ J ≤ I

def CondPrincipalProduct : Prop :=
  ∀ (I : Ideal A), I ≠ ⊥ → ∃ (J : Ideal A), (I * J).IsPrincipal ∧ I * J ≠ ⊥

def CondQuotientPIR : Prop :=
  ∀ (I : Ideal A), I ≠ ⊥ → IsPrincipalIdealRing (A ⧸ I)

def CondTwoGenerator : Prop :=
  ∀ (I : Ideal A) (a : A), I ≠ ⊥ → a ≠ 0 → a ∈ I → ∃ b : A, I = Ideal.span {a, b}

variable (K K' : Type*) [Field K] [Field K']
  [Algebra A K] [IsFractionRing A K] [Algebra A K'] [IsFractionRing A K']

noncomputable def localizationRingEquiv (h : K ≃ₐ[A] K') :
    FractionalIdeal A⁰ K ≃+* FractionalIdeal A⁰ K' :=
  FractionalIdeal.mapEquiv h

noncomputable def fractionFieldEquiv : K ≃ₐ[A] K' :=
  IsLocalization.algEquiv A⁰ K K'

end DedekindDomainEquiv
