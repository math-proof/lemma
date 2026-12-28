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
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms.Part2
public import Def.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part8
public import Structure.ChernConnection.Function.Function.Function.Type.Type.EqMul.EqMul.All_Eq_AddDel_Dbar.Type.Eq_Mul_Del.Eq_Del
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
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

