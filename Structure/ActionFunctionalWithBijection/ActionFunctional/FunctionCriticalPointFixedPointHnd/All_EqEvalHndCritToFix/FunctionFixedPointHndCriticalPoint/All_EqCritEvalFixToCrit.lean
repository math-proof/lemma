/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ArnoldConjecture.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part3
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HamiltonianVectorFields
public import Def.v1.Atlas.GeometryOfManifolds.code.ArnoldConjecture.Part3
public import Structure.ActionFunctional.Type.FunctionLoopSpaceReal.Type.FunctionCriticalPointLoopSpace.FunctionCriticalPointFunction_Real.All_EqCritEvalS.InjectiveCritEval
@[expose] public section
open DifferentialFormSpace


/-- Bijection between critical points of the action functional and fixed points of $\varphi$:
$\mathrm{Crit}(\mathcal{A}_H) \cong \mathrm{Fix}(\varphi)$. -/
structure ActionFunctionalWithBijection
    {Ω : ℕ → Type*} {VF : Type*}
    [inst : DifferentialFormSpace Ω VF]
    (S : SymplecticManifold Ω VF)
    (f : HamiltonianDiffeomorphism S)
    [hnd : IsNondegenerate S f]
    extends ActionFunctional S f where
  critToFix : CriticalPoint → hnd.FixedPoint
  critToFix_eval : ∀ (c : CriticalPoint) (g : Ω 0),
    hnd.eval (critToFix c) g = critEval c g
  fixToCrit : hnd.FixedPoint → CriticalPoint
  fixToCrit_eval : ∀ (x : hnd.FixedPoint) (g : Ω 0),
    critEval (fixToCrit x) g = hnd.eval x g
