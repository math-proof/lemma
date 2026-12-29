module
public import Def.v1.Atlas.AlgebraicGeometryI.code.CartierDivisorScheme.Part3
public import Lemma.Scheme.Atlas.v1.AlgebraicGeometryI.code.CartierDivisorScheme
public import Lemma.Scheme.Atlas.v1.AlgebraicGeometryI.code.CartierDivisorGroup
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.LocallyFactorialDivisors
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.DivisorsPicard
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.WeilDivisor
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.PicardGroup
public import Def.v1.Atlas.AlgebraicGeometryI.code.CartierDivisorGroup.Part2
public import Def.v1.Atlas.AlgebraicGeometryI.code.LocallyFactorialDivisors.Part7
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
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.WeilDivisor
public import Instance.v1.Atlas.AlgebraicGeometryI.code.PicardGroup
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.CohomologyPicard
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec14DivisorsPicard
import all Def.v1.Atlas.AlgebraicGeometryI.code.Lec14DivisorsPicard
open AlgebraicGeometry Scheme
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec14DivisorsPicard.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

universe u

namespace Lec14DivisorsPicard

section DivisorDegree
variable {Y : Type*} [DecidableEq Y]

/-- The degree of the zero divisor is `0`. -/
theorem weilDivisorDegree_zero :
  weilDivisorDegree (0 : WeilDivisor.Group Y) = 0 := by
  simp [weilDivisorDegree, Finsupp.sum]

/-- The degree map is additive: `deg(D₁ + D₂) = deg(D₁) + deg(D₂)`. -/
theorem weilDivisorDegree_add (D₁ D₂ : WeilDivisor.Group Y) :
  weilDivisorDegree (D₁ + D₂) = weilDivisorDegree D₁ + weilDivisorDegree D₂ := by
  simp only [weilDivisorDegree]
  rw [Finsupp.sum_add_index (by simp) (by intros; ring)]

end DivisorDegree
end Lec14DivisorsPicard
end
