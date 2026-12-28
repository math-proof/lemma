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
public import Theorem.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part2
public import Structure.LefschetzOp.All_Function.All_Eq_DInst
@[expose] public section
open DifferentialFormSpace


/-- The dual Lefschetz operator $\Lambda = L^*: \Omega^{p+2} \to \Omega^p$, the formal
$L^2$-adjoint of $L$. -/
structure DualLefschetz
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF] where
  Λ_op : ∀ {p : ℕ}, Ω (p + 2) → Ω p
