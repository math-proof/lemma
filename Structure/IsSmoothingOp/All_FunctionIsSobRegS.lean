/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HodgeTheory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part7
public import Class.HasSobolevSpaces.FunctionNat.Type.DifferentialFormSpace
public import Class.IsSmoothing.FunctionNat.Type.DifferentialFormSpace.HasSobolevSpaces.All_Function
@[expose] public section
open DifferentialFormSpace


/-- A smoothing operator $S: E \to E$ on an abstract topological vector space, characterized
by raising the Sobolev regularity by one order. -/
structure IsSmoothingOp {E : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
    (S : E →L[ℝ] E)
    (IsSobReg : ℕ → E → Prop) : Prop where
  sobolev_improvement : ∀ (s : ℕ) (α : E),
    IsSobReg s α → IsSobReg (s + 1) (S α)
