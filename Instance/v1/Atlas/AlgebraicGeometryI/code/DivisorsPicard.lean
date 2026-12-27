/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DivisorsPicard.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ClassGroup
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Def.v1.Atlas.AlgebraicGeometryI.code.DivisorsPicard

@[expose] public section

noncomputable section

open scoped nonZeroDivisors

namespace DivisorsPicard

/-- Localizing a Dedekind domain at a non-zero prime gives a DVR. -/
instance dedekind_localization_dvr (R : Type*) [CommRing R] [IsDomain R]
    [IsDedekindDomain R] (P : Ideal R) [P.IsPrime] [hP : Fact (P ≠ ⊥)] :
    IsDiscreteValuationRing (Localization.AtPrime P) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hP.out _

/-- Localizing a Dedekind domain at a non-zero prime gives a PID. -/
instance dedekind_localization_pid (R : Type*) [CommRing R] [IsDomain R]
    [IsDedekindDomain R] (P : Ideal R) [P.IsPrime] [Fact (P ≠ ⊥)] :
    IsPrincipalIdealRing (Localization.AtPrime P) := by
  haveI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    dedekind_localization_dvr R P
  exact inferInstance


/-- Polynomial rings in arbitrarily many variables over a field are UFDs. -/
instance mvPolynomial_ufd (k : Type*) [Field k] (σ : Type*) :
    UniqueFactorizationMonoid (MvPolynomial σ k) :=
  MvPolynomial.uniqueFactorizationMonoid σ


end DivisorsPicard
end
