module
public import Def.v1.Atlas.AlgebraicGeometryI.code.PicardProjective.Part7
public import Lemma.Scheme.Atlas.v1.AlgebraicGeometryI.code.PicardProjective
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.DivisorsPicard
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.PrincipalDivisorDegree
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.BezoutTheorem
public import Lemma.Scheme.Atlas.v1.AlgebraicGeometryI.code.LinearEquivDivisors
public import Lemma.Scheme.Atlas.v1.AlgebraicGeometryI.code.PowerSeriesUFD
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.PicardGroup
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.SmoothCurveDivisors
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
public import Abbrev.DivisorsPicard.Type.Type.Type
public import Def.v1.Atlas.AlgebraicGeometryI.code.PrincipalDivisorDegree.Part2
public import Def.v1.Atlas.AlgebraicGeometryI.code.BezoutTheorem
public import Def.v1.Atlas.AlgebraicGeometryI.code.LinearEquivDivisors.Part3
public import Instance.v1.Atlas.AlgebraicGeometryI.code.PowerSeriesUFD
public import Instance.v1.Atlas.AlgebraicGeometryI.code.PicardGroup
public import Def.v1.Atlas.AlgebraicGeometryI.code.SmoothCurveDivisors.Part2
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec15PicardDivisorClass
set_option maxHeartbeats 1600000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec15PicardDivisorClass.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

namespace Lec15PicardDivisorClass

open Module Polynomial LinearEquivDivisors


/-- Linear equivalence of Weil divisors modulo a chosen subgroup `P` of principal
divisors; abbreviation forwarding to `WeilLinearlyEquivalent`. -/
abbrev weilLinearlyEquivalent' {Y : Type*}
    (P : PrincipalDivisors Y)
    (D₁ D₂ : DivisorsPicard.WeilDivisorGroup Y) : Prop :=
  WeilLinearlyEquivalent P D₁ D₂

end Lec15PicardDivisorClass
end
