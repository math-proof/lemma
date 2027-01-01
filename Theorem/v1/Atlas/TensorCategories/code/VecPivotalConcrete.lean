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
public import Def.v1.Atlas.TensorCategories.code.VecPivotalConcrete
open CategoryTheory MonoidalCategory Module Category TensorCategories


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/VecPivotalConcrete.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe u


noncomputable section

variable (k : Type u) [Field k]

section FixDiamond



attribute [-instance] RigidCategory.toRightRigidCategory

set_option maxHeartbeats 800000 in
/-- Naturality of the concrete double-dual isomorphism: for any `f : V ⟶ W` in
`FGModuleCat k`, the square involving `f` and the iterated right adjoint mate of `f`
commutes. -/
lemma vecDoubleDualIsoConcrete_naturality {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    f ≫ (vecDoubleDualIsoConcrete k W).hom =
      (vecDoubleDualIsoConcrete k V).hom ≫ (rightAdjointMate (rightAdjointMate f)) := by
  apply InducedCategory.Hom.ext
  apply ModuleCat.Hom.ext
  show (vecDoubleDualIsoConcrete k W).hom.hom.hom ∘ₗ f.hom.hom =
       (rightAdjointMate (rightAdjointMate f)).hom.hom ∘ₗ
         (vecDoubleDualIsoConcrete k V).hom.hom.hom
  have hW : (vecDoubleDualIsoConcrete k W).hom.hom.hom = Module.Dual.eval k W := by
    simp [vecDoubleDualIsoConcrete, LinearEquiv.toFGModuleCatIso_hom]; rfl
  have hV : (vecDoubleDualIsoConcrete k V).hom.hom.hom = Module.Dual.eval k V := by
    simp [vecDoubleDualIsoConcrete, LinearEquiv.toFGModuleCatIso_hom]; rfl
  rw [hW, hV]
  have hram : (rightAdjointMate (rightAdjointMate f)).hom.hom =
      (rightAdjointMate f).hom.hom.dualMap :=
    FGModuleCat.rightAdjointMate_hom_eq_dualMap k (rightAdjointMate f)
  have hram1 : (rightAdjointMate f).hom.hom = f.hom.hom.dualMap :=
    FGModuleCat.rightAdjointMate_hom_eq_dualMap k f
  rw [hram, hram1]
  apply LinearMap.ext; intro v
  apply LinearMap.ext; intro ψ
  rfl

/-- Monoidality of the concrete double-dual isomorphism: it factors the iso
`(V ⊗ W) ≅ ((V ⊗ W)*)*` through the iso `V ≅ (V*)*` tensored with `W ≅ (W*)*`,
followed by the tensor-coherence iso. -/
lemma vecDoubleDualIsoConcrete_monoidality (V W : FGModuleCat.{u} k) :
    (vecDoubleDualIsoConcrete k (V ⊗ W)).hom =
      ((vecDoubleDualIsoConcrete k V).hom ⊗ₘ (vecDoubleDualIsoConcrete k W).hom) ≫
        (vecTensorCoherenceIsoConcrete k V W).hom := by
  simp only [vecTensorCoherenceIsoConcrete, Iso.trans_hom, tensorIso_hom]
  rw [tensorHom_comp_tensorHom_assoc]
  simp [Iso.hom_inv_id]

set_option maxHeartbeats 800000 in
/-- The left quantum trace of the concrete double-dual isomorphism on the unit object
equals the identity of the unit — equivalently, `dim(𝟙) = 1` in `Vec_k`. -/
lemma vecDoubleDualIsoConcrete_dimUnit :
    leftQuantumTrace (FGModuleCat k) (vecDoubleDualIsoConcrete k (𝟙_ (FGModuleCat k))).hom =
    𝟙 (𝟙_ (FGModuleCat k)) := by

  have h1 : (leftQuantumTrace (FGModuleCat k)
      (vecDoubleDualIsoConcrete k (𝟙_ (FGModuleCat k))).hom).hom.hom 1 =
      (Module.finrank k (𝟙_ (FGModuleCat.{u} k)) : k) := by
    change (contractLeft k (Dual k (𝟙_ (FGModuleCat.{u} k))))
      (TensorProduct.map (Dual.eval k (𝟙_ (FGModuleCat.{u} k))) LinearMap.id
        (coevaluation k (𝟙_ (FGModuleCat.{u} k)) 1)) = _
    rw [coevaluation_apply_one]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, contractLeft_apply,
      Dual.eval_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
      Finset.sum_const, Nat.smul_one_eq_cast]
    congr 1
    rw [Finset.card_univ]
    exact (Module.finrank_eq_card_basis (Basis.ofVectorSpace k (𝟙_ (FGModuleCat.{u} k)))).symm

  have h2 : Module.finrank k ↥(𝟙_ (FGModuleCat.{u} k)) = 1 := Module.finrank_self k
  have h3 : (leftQuantumTrace (FGModuleCat k)
      (vecDoubleDualIsoConcrete k (𝟙_ (FGModuleCat k))).hom).hom.hom 1 = (1 : k) := by
    rw [h1, h2, Nat.cast_one]

  exact InducedCategory.Hom.ext (ModuleCat.Hom.ext (LinearMap.ext_ring h3))

end FixDiamond
end
