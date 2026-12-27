/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ChernClassProperties.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Theorem.v1.Atlas.GeometryOfManifolds.code.CompatibleComplexStructures
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.CompatibleComplexStructures
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.ConnectionsCurvature
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds.Part3
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.LinearAlgebra.Orientation
public import Structure.v1.Atlas.GeometryOfManifolds.code.ChernClassProperties

@[expose] public section

set_option autoImplicit false

open SymplecticLinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

section ChernWeil
variable {EModel : Type*} [NormedAddCommGroup EModel] [NormedSpace ℝ EModel]
variable {HModel : Type*} [TopologicalSpace HModel]
variable {I : ModelWithCorners ℝ EModel HModel}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HModel M] [IsManifold I ⊤ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {E : M → Type*} [TopologicalSpace (Bundle.TotalSpace F E)]
variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
variable [∀ x, TopologicalSpace (E x)]
variable [FiberBundle F E] [VectorBundle ℂ F E]
variable {Ω : ℕ → Type*} [∀ p, AddCommGroup (Ω p)] [∀ p, Module ℝ (Ω p)]
variable {d : ∀ {p : ℕ}, Ω p → Ω (p + 1)}
variable {d_squared : ∀ {p : ℕ} (α : Ω p), d (d α) = 0}
variable {r : ℕ} {totalAlg : Type*} [CommRing totalAlg]
variable {intCoh : IsIntegralCohomologyClass Ω d}


/-- The Chern–Weil map applied to a curvature-like matrix $A$, producing the corresponding
characteristic form via `embed` and `extract`. -/
def ComplexVectorBundleData.chernWeilMapDef
    (bundle : ComplexVectorBundleData I M F E Ω d d_squared intCoh r totalAlg)
    (A : Matrix (Fin r) (Fin r) (Ω 2)) : Ω (2 * r - 1 + 1) :=
  bundle.extract (totalChernForm (A.map bundle.embed) bundle.chernWeilParam)

/-- The top Chern form representative $c_r(E, \nabla)$ obtained from the bundle's curvature
matrix via Chern–Weil. -/
def ComplexVectorBundleData.topChernRep
    (bundle : ComplexVectorBundleData I M F E Ω d d_squared intCoh r totalAlg) :
    Ω (2 * r - 1 + 1) :=
  bundle.chernWeilMapDef bundle.curvatureMatrix

end ChernWeil

