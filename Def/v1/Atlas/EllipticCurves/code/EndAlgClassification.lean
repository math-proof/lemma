module
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.RingInvo
public import Def.v1.Atlas.EllipticCurves.code.EndAlgebra.Part4
public import Instance.AddCommGroup.EndomorphismAlgebra
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.EndAlgebra
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.EndomorphismAlgebra
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import Def.v1.Atlas.EllipticCurves.code.TorsionEndomorphism.Part3
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.TorsionEndomorphism
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.GroupTheory.Archimedean
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Def.v1.Atlas.EllipticCurves.code.EndomorphismAlgebra.Part3
public import Instance.Nontrivial.Type
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.SimpleRing.Basic
public import Class.v1.Atlas.EllipticCurves.code.EndAlgClassification
open Module
open scoped Quaternion TensorProduct


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndAlgClassification.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace PositiveDefiniteInvolutionAlgebra

variable {A : Type*} [Ring A] [Algebra ℚ A] [PositiveDefiniteInvolutionAlgebra A]

/-- The reduced trace `tr(a) = N(a + 1) - N(a) - 1`, induced by the reduced norm. -/
noncomputable def traceMap (a : A) : ℚ :=
  normMap (a + 1) - normMap a - 1

end PositiveDefiniteInvolutionAlgebra
