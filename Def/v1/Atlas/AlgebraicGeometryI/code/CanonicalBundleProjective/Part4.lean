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
public import Instance.v1.Atlas.AlgebraicGeometryI.code.CanonicalBundleProjective.Part3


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

namespace CanonicalBundleProj

open QCohProjective TwistSheaf

variable (k : Type u) [Field k] (n : ℕ)

/-- The cotangent (Kähler differentials) sheaf on `P^n`, presented as a graded module. -/
opaque cotangentSheafGM : GradedModuleData.{u, u} k n

/-- The canonical bundle of `P^n` (top exterior power of the cotangent sheaf), as a graded
module. By Prop 36 (Lec 20) this equals `O(-(n+1))`. -/
opaque canonicalBundleGM : GradedModuleData.{u, u} k n

/-- Specialisation to `P^1`: `K_{P^1} = O(-2)`. -/
def HasTwistDegree (M : GradedModuleData.{u, u} k n) (d : ℤ) : Prop :=
  ∀ i : ℤ, Nonempty (GrLinEquiv k n M (serreTwist k n d) i)

end CanonicalBundleProj
end
