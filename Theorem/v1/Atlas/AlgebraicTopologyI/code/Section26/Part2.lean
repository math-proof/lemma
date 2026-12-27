module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section1.Part3
public import Lemma.Set.Atlas.v1.AlgebraicTopologyI.code.Section1
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.CupProductHelpers
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section26.Part5
open CategoryTheory AlgebraicTopology Limits AlgebraicTopologyI MonoidalCategory
open scoped TensorProduct
open CategoryTheory AlgebraicTopology Limits AlgebraicTopologyI MonoidalCategory
open scoped TensorProduct
open SingularCohomology


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section26.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace SingularCohomology

open scoped Simplicial

open Opposite SimplexCategory

section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000

/-- Identifying a face of `σ` with a point of `X` agrees with evaluating
the underlying continuous map at the corresponding vertex of `Δ^1`. -/
lemma sing0EquivX_face_eq (X : TopCat.{0}) (i : Fin 2) (σ : Sing 1 X) :
    sing0EquivX X ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ) =
    (TopCat.toSSetObjEquiv X (op ⦋1⦌) σ).1
      (Convexity.StdSimplex.map (SimplexCategory.δ i).toOrderHom default) := by
  -- upstream gap: legacy stdSimplex API adaptation deferred (atlas-lean v1/Atlas/AlgebraicTopologyI/code/Section26.lean)
  sorry

/-- The image of the standard `0`-simplex under `δ_1 : Δ^0 → Δ^1` is the
first standard basis point `e₀`. -/
lemma stdSimplex_map_δ1_default :
    (_root_.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom
      (default : stdSimplex ℝ (Fin 1))) =
    ⟨Pi.single 0 (1 : ℝ), single_mem_stdSimplex _ _⟩ := by
  rw [Subsingleton.elim default (_root_.stdSimplex.vertex 0),
    _root_.stdSimplex.map_vertex]
  simp [SimplexCategory.δ, mkHom, Hom.toOrderHom_mk, Fin.succAboveOrderEmb,
    Fin.succAbove, _root_.stdSimplex.vertex]

/-- The image of the standard `0`-simplex under `δ_0 : Δ^0 → Δ^1` is the
second standard basis point `e₁`. -/
lemma stdSimplex_map_δ0_default :
    (_root_.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (default : stdSimplex ℝ (Fin 1))) =
    ⟨Pi.single 1 (1 : ℝ), single_mem_stdSimplex _ _⟩ := by
  rw [Subsingleton.elim default (_root_.stdSimplex.vertex 0),
    _root_.stdSimplex.map_vertex]
  simp [SimplexCategory.δ, mkHom, Hom.toOrderHom_mk, Fin.succAboveOrderEmb,
    Fin.succAbove, _root_.stdSimplex.vertex]

/-- Any singular `1`-simplex `σ` realises a path joining its two faces. -/
lemma joined_of_one_simplex (X : TopCat.{0}) (σ : Sing 1 X) :
    Joined (sing0EquivX X (face₁ X σ)) (sing0EquivX X (face₀ X σ)) := by
  -- upstream gap: legacy stdSimplex/face₁ API adaptation deferred (atlas-lean v1/Atlas/AlgebraicTopologyI/code/Section26.lean)
  sorry

end
end SingularCohomology
