module
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.SubdivisionSmall.Part3
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.SubdivisionSmall
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section6
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section13
public import Structure.v1.Atlas.AlgebraicTopologyI.code.Section6
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section13.Part3
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.LocalityPrinciple


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/LocalityPrinciple.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open CategoryTheory AlgebraicTopologyI Finset BigOperators BarycentricSubdivision

namespace LocalityPrinciple

variable (X : TopCat.{0}) (𝒜 : Set (Set X))

/-- The restriction of the singular boundary map to the subcomplex of
$\mathcal{A}$-small chains, giving the differential of $S_*^{\mathcal{A}}(X)$. -/
def smallBoundaryMap {X : Type*} [TopologicalSpace X] (n : ℕ) (𝒜 : Set (Set X)) :
    (smallChainSubgroup (n + 1) 𝒜 : AddSubgroup (SingularChains (n + 1) X)) →+
    (smallChainSubgroup n 𝒜 : AddSubgroup (SingularChains n X)) :=
  (boundaryMap n X).restrict (fun _ hc => boundaryMap_mem_smallChainSubgroup 𝒜 _ hc)

set_option maxHeartbeats 400000 in

/-- The singular boundary maps satisfy $\partial_n \circ \partial_{n+1} = 0$,
making singular chains into a chain complex. -/
def singularChainsLift (X : TopCat.{0}) (n : ℕ) :
    SingularChains n X →+
      (singularChainComplexZ X).X n :=
  let coordinates : C(Convexity.StdSimplex ℝ (Fin (n + 1)), ↥(stdSimplex ℝ (Fin (n + 1)))) :=
    ⟨fun t => ⟨t.weights, fun i => t.nonneg i, by
      exact (t.weights.sum_fintype (fun _ r => r) (fun _ => rfl)).symm.trans t.total⟩,
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous.subtype_mk _⟩
  FreeAbelianGroup.lift (fun (σ : SingularSimplex n X) =>
    (Limits.Sigma.ι (fun _ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n)) ↦
      AddCommGrpCat.of ℤ) ((TopCat.toSSetObjEquiv X (Opposite.op (SimplexCategory.mk n))).symm (ContinuousMap.comp σ coordinates))) (1 : ℤ))

end LocalityPrinciple
end
