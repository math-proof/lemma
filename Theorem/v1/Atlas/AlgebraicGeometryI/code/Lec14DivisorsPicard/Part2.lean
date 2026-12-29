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
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.Lec14DivisorsPicard
public import Abbrev.Lec14DivisorsPicard.Type.Type.Type
open AlgebraicGeometry CategoryTheory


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

section DedekindCartier

open scoped nonZeroDivisors

variable (A : Type*) [CommRing A] [IsDomain A] [IsDedekindDomain A]

variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

example : CommGroup (cartierDivisorGroupAlg A K) := inferInstance

end DedekindCartier

section WeilCartierGeneral

open LocallyFactorialDivisors

variable (R : Type*) [CommRing R] [IsDomain R]

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

end WeilCartierGeneral

section WeilCartierDedekind

open scoped nonZeroDivisors

open IsDedekindDomain

variable (A : Type*) [CommRing A] [IsDomain A] [IsDedekindDomain A]

variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

end WeilCartierDedekind

section PicardGroup

open scoped nonZeroDivisors

variable (A : Type*) [CommRing A] [IsDomain A] [IsDedekindDomain A]

variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

end PicardGroup

section LineBundlesCartier

open InvertibleSheaves

variable (R : Type u) [CommRing R]

example : CommGroup (CommRing.Pic R) := inferInstance

end LineBundlesCartier
end Lec14DivisorsPicard
end
