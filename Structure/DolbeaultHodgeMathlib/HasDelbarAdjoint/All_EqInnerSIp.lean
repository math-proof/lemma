/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DolbeaultHodgeMathlib.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Def.v1.Atlas.GeometryOfManifolds.code.DolbeaultHodgeMathlib.Part2
public import Structure.DolbeaultHodgeMathlib.DolbeaultData.All_FunctionDiffFormS.All_FunctionDiffFormS.All_FunctionDiffFormS_Add_1.All_EqDelbarDelbar_0.All_EqDelbar_AddDelbarS.All_EqDelbar_SMul_Delbar.All_EqBox_bar_AddDelbarDelbar_star_Delbar_starDelbar.All_EqDelbar_star_AddDelbar_starS.All_EqDelbar_star_SMul_Delbar_star
@[expose] public section
open ContinuousAlternatingMap


namespace DolbeaultHodgeMathlib

/-- The adjointness relation $\langle \bar\partial \alpha, \beta \rangle = \langle \alpha,
\bar\partial^* \beta \rangle$ between $\bar\partial$ and $\bar\partial^*$. -/
structure HasDelbarAdjoint {n : ℕ} (ip : L2InnerProduct n) (dol : DolbeaultData n) : Prop where
  adj : ∀ {k : ℕ} (α : DiffForm n k) (β : DiffForm n (k + 1)),
    ip.inner (dol.delbar α) β = ip.inner α (dol.delbar_star β)

end DolbeaultHodgeMathlib
