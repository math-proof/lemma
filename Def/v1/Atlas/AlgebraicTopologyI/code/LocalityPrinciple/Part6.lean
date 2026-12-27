module
public import Def.v1.Atlas.AlgebraicTopologyI.code.LocalityPrinciple.Part5
import all Def.v1.Atlas.AlgebraicTopologyI.code.LocalityPrinciple.Part2
import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.LocalityPrinciple

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/LocalityPrinciple.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

@[expose] public section
open CategoryTheory AlgebraicTopologyI
namespace LocalityPrinciple
noncomputable section

private def liftComm (X : TopCat.{0}) (n : ℕ) :
    AddCommGrpCat.ofHom (singularChainsLift X (n + 1)) ≫ (singularChainComplexZ X).d (n + 1) n =
    AddCommGrpCat.ofHom (boundaryMap n X) ≫ AddCommGrpCat.ofHom (singularChainsLift X n) := by
  -- Atlas singularChainsLift_comm is admitted upstream.
  sorry

/-- The chain complex $S_*^{\mathcal{A}}(X)$ of $\mathcal{A}$-small singular chains,
with differentials inherited from the singular chain complex (Definition 11.3). -/
def smallSingularChainComplex (X : TopCat.{0}) (𝒜 : Set (Set X)) :
    ChainComplex AddCommGrpCat ℕ :=
  ChainComplex.of
    (fun n => AddCommGrpCat.of (smallChainSubgroup (X := X) n 𝒜))
    (fun n => AddCommGrpCat.ofHom (smallBoundaryMap (X := X) n 𝒜))
    (fun n => by
      ext ⟨x, hx⟩
      change boundaryMap n X (boundaryMap (n + 1) X x) = 0
      apply singularChainsLift_injective X n
      have h (i : ℕ) (y : SingularChains (i + 1) X) :
          singularChainsLift X i (boundaryMap i X y) =
            ((singularChainComplexZ X).d (i + 1) i) (singularChainsLift X (i + 1) y) :=
        congrArg (fun f => (AddCommGrpCat.Hom.hom f) y) (liftComm X i).symm
      rw [map_zero, h, h]
      exact congrArg (fun f => (AddCommGrpCat.Hom.hom f) (singularChainsLift X (n + 2) x))
        ((singularChainComplexZ X).d_comp_d (n + 2) (n + 1) n))

/-- The map from $\mathcal{A}$-small chains into the categorical singular chain
complex at degree `n`, defined by first including into all singular chains and then
applying `singularChainsLift`. -/
def smallChainsToChainComplex (X : TopCat.{0}) (𝒜 : Set (Set X)) (n : ℕ) :
    (smallSingularChainComplex X 𝒜).X n ⟶ (singularChainComplexZ X).X n :=
  AddCommGrpCat.ofHom ((singularChainsLift X n).comp (smallChainSubgroup (X := X) n 𝒜).subtype)

/-- The chain map $\iota : S_*^{\mathcal{A}}(X) \hookrightarrow S_*(X)$ embedding
the subcomplex of $\mathcal{A}$-small chains into the singular chain complex.
The locality principle asserts this is a quasi-isomorphism. -/
def smallSingularInclusion (X : TopCat.{0}) (𝒜 : Set (Set X)) :
    smallSingularChainComplex X 𝒜 ⟶ singularChainComplexZ X := {
  f := fun i => smallChainsToChainComplex X 𝒜 i
  comm' := fun i j hij => by
    obtain ⟨rfl⟩ : j + 1 = i := hij
    simp only [smallChainsToChainComplex, smallSingularChainComplex]
    rw [ChainComplex.of_d]
    have h := liftComm X j
    ext ⟨x, hx⟩
    change (AddCommGrpCat.Hom.hom ((singularChainComplexZ X).d (j + 1) j))
        ((singularChainsLift X (j + 1)) x) =
      (singularChainsLift X j) ((boundaryMap j X) x)
    exact congrArg (fun f => (AddCommGrpCat.Hom.hom f) x) h
}

end
end LocalityPrinciple
