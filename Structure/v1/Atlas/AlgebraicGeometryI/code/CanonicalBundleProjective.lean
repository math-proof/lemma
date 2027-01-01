/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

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
public import Instance.v1.Atlas.AlgebraicGeometryI.code.CanonicalBundleProjective.Part2
public import Abbrev.CanonicalBundleProj.Type.Int.GradedModuleData.GradedModuleData.Nat.Type


public noncomputable section

open KaehlerDifferential Module CanonicalSheafDef

universe u

namespace CanonicalBundleProj

open QCohProjective

variable (k : Type u) [Field k] (n : ℕ)

/-- A short exact sequence of graded `k`-modules on `P^n`, given by maps in every degree
together with proofs of injectivity, surjectivity and exactness in the middle. -/
structure GradedSES where
  left : GradedModuleData.{u, u} k n
  middle : GradedModuleData.{u, u} k n
  right : GradedModuleData.{u, u} k n
  f : ∀ d : ℤ, GrLinMap k n left middle d
  g : ∀ d : ℤ, GrLinMap k n middle right d
  f_injective : ∀ d : ℤ, Function.Injective (f d)
  g_surjective : ∀ d : ℤ, Function.Surjective (g d)
  exact_middle : ∀ (d : ℤ) (x : middle.component d),
    @Eq (right.component d) (g d x)
      (@Zero.zero (right.component d) (right.instACG d).toAddCommMonoid.toZero) ↔
    ∃ a : left.component d, (f d) a = x

end CanonicalBundleProj
end
