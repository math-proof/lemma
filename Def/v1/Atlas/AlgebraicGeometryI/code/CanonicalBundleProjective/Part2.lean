module
public import Def.v1.Atlas.AlgebraicGeometryI.code.CanonicalBundleGeneral
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.CanonicalBundleGeneral
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.CanonicalSheafDef
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.TwistSheaf
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Def.v1.Atlas.AlgebraicGeometryI.code.CanonicalSheafDef
public import Abbrev.CanonicalSheafDef.Type.Ideal.Type
public import Def.v1.Atlas.AlgebraicGeometryI.code.TwistSheaf.Part2
public import Instance.v1.Atlas.AlgebraicGeometryI.code.CanonicalBundleProjective


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open KaehlerDifferential Module CanonicalSheafDef

universe u

section KahlerMvPolynomial

variable (k : Type u) [Field k] (n : ℕ)

/-- Coordinate isomorphism between Kähler differentials of `k[x₀,…,x_n]` and the rank-`(n+1)`
free module. -/
def kahler_mvPolynomial_equivFun :
    Ω[PolyRing k n⁄k] ≃ₗ[PolyRing k n] (Fin (n + 1) → PolyRing k n) :=
  (kahlerBasis_mvPolynomial k n).equivFun

end KahlerMvPolynomial
end
