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
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.CanonicalBundleProjective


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

/-- The Kähler differential module of `k[x₀,…,x_n]` is finitely generated. -/
instance kahler_mvPolynomial_finite :
    Module.Finite (PolyRing k n) (Ω[PolyRing k n⁄k]) :=
  Module.Finite.of_basis (kahlerBasis_mvPolynomial k n)

end KahlerMvPolynomial
end
