/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/NijenhuisGoals.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Def.v1.Atlas.GeometryOfManifolds.code.NijenhuisGoals
@[expose] public section
open DifferentialFormSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
/-- A $(0,1)$-form on a manifold with almost complex structure $J$: real and imaginary parts
$\alpha = \mathrm{re} + i\, \mathrm{im}$ satisfying the type condition
$\mathrm{im}(X) = \mathrm{re}(JX)$, so $\alpha \in \wedge^{0,1} T^*M$. -/
structure Form01OnMfd {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (Jstr : ACSOnMfd I M) where
  re : ∀ x : M, TangentSpace I x →L[ℝ] ℝ
  im : ∀ x : M, TangentSpace I x →L[ℝ] ℝ
  type_cond : ∀ (X : ∀ x : M, TangentSpace I x) (x : M),
    (im x) (X x) = (re x) (Jstr.J x (X x))
