module
public import Mathlib
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Def.v1.Atlas.TensorCategories.code.PivotalSpherical.Part3
public import Structure.TensorCategories.Proposition_1_37_1.All_GgGgEqLeftQuantumTrace.All_EqLeftQuantumTrace_Gg_Hom_AddLeftQuantumTraceS.All_GgEqLeftQuantumTraceS.All_EqLeftQuantumTraceS_Gg.All_EqRightQuantumTraceS_Gg
public import Structure.TensorCategories.Proposition_1_38_5_IsCharacter.All_GgEqPivotalDimensionS.All_EqPivotalDimension_Biprod.EqPivotalDimension_TensorUnit_Id
public import Class.TensorCategories.SphericalCategory
public import Structure.TensorCategories.Proposition_1_37_3.All_Eq_AddLeftQuantumTraceS.All_Eq_AddRightQuantumTraceS
public import Theorem.Category.Atlas.v1.TensorCategories.code.PivotalSpherical
public import Lemma.Category.Atlas.v1.TensorCategories.code.VecInstances
public import Lemma.Category.Atlas.v1.TensorCategories.code.VecDualMapBridge
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Abbrev.v1.Atlas.TensorCategories.code.TensorCategoryDef
public import Def.v1.Atlas.TensorCategories.code.TensorExact.Part3
public import Class.TensorCategories.MultitensorCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
public import Class.TensorCategories.TensorCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
public import Abbrev.TensorCategories.Prop.Type.Type.Definition_1_13_3_MultiringCategory
public import Abbrev.TensorCategories.Prop.Type.Type.Definition_1_13_3_RingCategory
public import Abbrev.TensorCategories.Prop.Type.Type.def_1_13_3_multiring_category
public import Abbrev.TensorCategories.Prop.Type.Type.def_1_13_3_ring_category
public import Class.TensorCategories.IsSemisimpleCategory.Type.Category.Preadditive.HasZeroMorphisms
public import Class.TensorCategories.HasFinitelyManySimples.Type.Category.HasZeroMorphisms
public import Abbrev.TensorCategories.Prop.Type.Type
public import Abbrev.Prop.Type.Type
public import Lemma.Category.Atlas.v1.TensorCategories.code.TensorCategoryDef
public import Theorem.v1.Atlas.TensorCategories.code.VecInstances.Part2
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Instance.RigidCategory.Vec
public import Instance.LeftRigidCategory.Vec
public import Instance.LocallyFiniteCategory.Type.Vec
public import Instance.MultitensorCategory.Type.Vec
public import Instance.TensorCategory.Type.Vec
public import Abbrev.VecInstances.SimeqEndTensorUnitMonoidalCategoryStructFGModuleCat.Type
public import Theorem.v1.Atlas.TensorCategories.code.VecDualMapBridge
public import Def.v1.Atlas.TensorCategories.code.VecSphericalConcrete
open CategoryTheory MonoidalCategory Module Category


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/VecSphericalConcrete.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe u


attribute [-instance] RigidCategory.toRightRigidCategory

set_option maxHeartbeats 800000


noncomputable section

variable (k : Type u) [Field k]

/-- Evaluating the concrete pivotal dimension of `V` at `1 ∈ k` yields `dim_k(V)`,
recovering the classical identification of categorical and linear dimensions. -/
lemma vecPivotalDim_apply_one (V : FGModuleCat.{u} k) :
    (vecPivotalDim k V).hom.hom 1 = (Module.finrank k V : k) := by

  simp only [vecPivotalDim, vecLeftQuantumTrace]

  change (contractLeft k (Dual k V))
    (TensorProduct.map ((Module.evalEquiv k V).toFGModuleCatIso.hom.hom.hom) LinearMap.id
      (coevaluation k V 1)) = (Module.finrank k V : k)

  have heval : (Module.evalEquiv k V).toFGModuleCatIso.hom.hom.hom = Dual.eval k V := rfl
  rw [heval, coevaluation_apply_one]

  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, contractLeft_apply,
    Dual.eval_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
    Finset.sum_const, Nat.smul_one_eq_cast]
  congr 1
  rw [Finset.card_univ]
  exact (Module.finrank_eq_card_basis (Basis.ofVectorSpace k V)).symm

/-- The sphericality condition for `FGModuleCat k`: the concrete pivotal dimension
of `V` agrees with that of its dual `V*`, since `dim_k V = dim_k V*`. -/
lemma vec_spherical_condition (V : FGModuleCat.{u} k) :
    vecPivotalDim k V = vecPivotalDim k (Vᘁ) := by


  have h1 : (vecPivotalDim k V).hom.hom 1 = (Module.finrank k V : k) :=
    vecPivotalDim_apply_one k V

  have h2 : (vecPivotalDim k (Vᘁ)).hom.hom 1 = (Module.finrank k (Dual k V) : k) := by
    simp only [vecPivotalDim, vecLeftQuantumTrace]
    change (contractLeft k (Dual k (Dual k V)))
      (TensorProduct.map
        ((Module.evalEquiv k (Dual k V)).toFGModuleCatIso.hom.hom.hom) LinearMap.id
        (coevaluation k (Dual k V) 1)) = (Module.finrank k (Dual k V) : k)
    have heval : (Module.evalEquiv k (Dual k V)).toFGModuleCatIso.hom.hom.hom =
        Dual.eval k (Dual k V) := rfl
    rw [heval, coevaluation_apply_one]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, contractLeft_apply,
      Dual.eval_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
      Finset.sum_const, Nat.smul_one_eq_cast]
    congr 1
    rw [Finset.card_univ]
    exact (Module.finrank_eq_card_basis (Basis.ofVectorSpace k (Dual k V))).symm

  have h3 : (vecPivotalDim k V).hom.hom 1 = (vecPivotalDim k (Vᘁ)).hom.hom 1 := by
    rw [h1, h2]
    congr 1
    exact (Subspace.dual_finrank_eq (K := k) (V := V)).symm

  exact InducedCategory.Hom.ext (ModuleCat.Hom.ext (LinearMap.ext_ring h3))

end
