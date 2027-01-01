module
public import Mathlib.CategoryTheory.Monoidal.Category
public import Structure.v1.Atlas.TensorCategories.code.ModuleCategory.Part2
public import Abbrev.CategoryTheory.TypeMax.Definition_2_2_1
public import Def.v1.Atlas.TensorCategories.code.ExactModuleCategory.Part4
public import Theorem.Category.Atlas.v1.TensorCategories.code.ExactModuleCategory
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Theorem.v1.Atlas.TensorCategories.code.InternalHom.Part2
set_option maxHeartbeats 800000


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/InternalHom.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe v₁ v₂ u₁ u₂


namespace CategoryTheory

open Category MonoidalCategory LeftModCat

export HasModuleInternalHom (moduleIHom moduleIHomEquiv moduleIHomEquiv_natural)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [LeftModuleCategory C M]
    [HasModuleInternalHom C M]

/-- The internal Hom adjunction equivalence
`(X ⊗ᵐ m ⟶ n) ≃ (X ⟶ moduleIHom m n)`, packaged as a standalone definition. -/
def moduleIHom_adjunction (X : C) (m n : M) :
    (X ⊗ᵐ m ⟶ n) ≃ (X ⟶ moduleIHom (C := C) m n) :=
  moduleIHomEquiv X m n

/-- The natural isomorphism `Hom(𝟙_ C ⊗ᵐ m, n) ≅ Hom(m, n)` coming from the unit
isomorphism `actℓ_ m : 𝟙_ C ⊗ᵐ m ≅ m`. -/
def moduleIHom_unit_iso (m n : M) :
    moduleIHom (C := C) (𝟙_ C ⊗ᵐ m) n ≅ moduleIHom m n where
  hom := moduleIHomEquiv _ m n
    ((moduleIHom (C := C) (𝟙_ C ⊗ᵐ m) n) ◁ᵐ (actℓ_ m).inv ≫ moduleIHomEv (𝟙_ C ⊗ᵐ m) n)
  inv := moduleIHomEquiv _ (𝟙_ C ⊗ᵐ m) n
    ((moduleIHom (C := C) m n) ◁ᵐ (actℓ_ m).hom ≫ moduleIHomEv m n)
  hom_inv_id := by
    apply (moduleIHomEquiv _ (𝟙_ C ⊗ᵐ m) n).symm.injective
    rw [moduleIHomEquiv_symm_eq, actWhiskerRight_comp, assoc]
    have h1 : (moduleIHomEquiv _ (𝟙_ C ⊗ᵐ m) n
          (moduleIHom (C := C) m n ◁ᵐ (actℓ_ m).hom ≫ moduleIHomEv m n)) ▷ᵐ (𝟙_ C ⊗ᵐ m) ≫
        moduleIHomEv (𝟙_ C ⊗ᵐ m) n =
        moduleIHom (C := C) m n ◁ᵐ (actℓ_ m).hom ≫ moduleIHomEv m n := by
      rw [← moduleIHomEquiv_symm_eq, Equiv.symm_apply_apply]
    rw [h1]
    have whiskerInterchangeAssoc {X₁ X₂ : C} {M₁ M₂ Z : M}
        (f : X₁ ⟶ X₂) (g : M₁ ⟶ M₂) (k : (X₂ ⊗ᵐ M₂) ⟶ Z) :
        (f ▷ᵐ M₁ ≫ X₂ ◁ᵐ g) ≫ k = (X₁ ◁ᵐ g ≫ f ▷ᵐ M₂) ≫ k := by
      have hbase : f ▷ᵐ M₁ ≫ X₂ ◁ᵐ g = X₁ ◁ᵐ g ≫ f ▷ᵐ M₂ := by
        have h1 := LeftModuleCategory.actTensorHom_def (M := M) f g
        have h2 := LeftModuleCategory.actTensorHom_comp (M := M) (𝟙 X₁) g f (𝟙 M₂)
        rw [id_comp, comp_id] at h2
        rw [LeftModuleCategory.actTensorHom_def, LeftModuleCategory.actTensorHom_def] at h2
        simp at h2
        rw [← h1, ← h2]
      rw [hbase]
    rw [← assoc, whiskerInterchangeAssoc, assoc]
    have h2 : (moduleIHomEquiv _ m n
          (moduleIHom (C := C) (𝟙_ C ⊗ᵐ m) n ◁ᵐ (actℓ_ m).inv ≫ moduleIHomEv (𝟙_ C ⊗ᵐ m) n)) ▷ᵐ m ≫
        moduleIHomEv m n =
        moduleIHom (C := C) (𝟙_ C ⊗ᵐ m) n ◁ᵐ (actℓ_ m).inv ≫ moduleIHomEv (𝟙_ C ⊗ᵐ m) n := by
      rw [← moduleIHomEquiv_symm_eq, Equiv.symm_apply_apply]
    have whiskerLeftCompAssoc {X : C} {M₁ M₂ M₃ Z : M}
        (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (k : (X ⊗ᵐ M₃) ⟶ Z) :
        X ◁ᵐ (f ≫ g) ≫ k = X ◁ᵐ f ≫ X ◁ᵐ g ≫ k := by
      have hcomp : X ◁ᵐ (f ≫ g) = X ◁ᵐ f ≫ X ◁ᵐ g := by
        have h' := LeftModuleCategory.actTensorHom_comp (M := M) (𝟙 X) f (𝟙 X) g
        simp [LeftModuleCategory.actTensorHom_def] at h'
        exact h'.symm
      rw [hcomp, assoc]
    rw [h2, ← whiskerLeftCompAssoc, Iso.hom_inv_id,
      LeftModuleCategory.actWhiskerLeft_id, id_comp]
    rfl
  inv_hom_id := by
    apply (moduleIHomEquiv _ m n).symm.injective
    rw [moduleIHomEquiv_symm_eq, actWhiskerRight_comp, assoc]
    have h1 : (moduleIHomEquiv _ m n
          (moduleIHom (C := C) (𝟙_ C ⊗ᵐ m) n ◁ᵐ (actℓ_ m).inv ≫ moduleIHomEv (𝟙_ C ⊗ᵐ m) n)) ▷ᵐ m ≫
        moduleIHomEv m n =
        moduleIHom (C := C) (𝟙_ C ⊗ᵐ m) n ◁ᵐ (actℓ_ m).inv ≫ moduleIHomEv (𝟙_ C ⊗ᵐ m) n := by
      rw [← moduleIHomEquiv_symm_eq, Equiv.symm_apply_apply]
    rw [h1]
    have whiskerInterchangeAssoc {X₁ X₂ : C} {M₁ M₂ Z : M}
        (f : X₁ ⟶ X₂) (g : M₁ ⟶ M₂) (k : (X₂ ⊗ᵐ M₂) ⟶ Z) :
        (f ▷ᵐ M₁ ≫ X₂ ◁ᵐ g) ≫ k = (X₁ ◁ᵐ g ≫ f ▷ᵐ M₂) ≫ k := by
      have hbase : f ▷ᵐ M₁ ≫ X₂ ◁ᵐ g = X₁ ◁ᵐ g ≫ f ▷ᵐ M₂ := by
        have h1 := LeftModuleCategory.actTensorHom_def (M := M) f g
        have h2 := LeftModuleCategory.actTensorHom_comp (M := M) (𝟙 X₁) g f (𝟙 M₂)
        rw [id_comp, comp_id] at h2
        rw [LeftModuleCategory.actTensorHom_def, LeftModuleCategory.actTensorHom_def] at h2
        simp at h2
        rw [← h1, ← h2]
      rw [hbase]
    rw [← assoc, whiskerInterchangeAssoc, assoc]
    have h2 : (moduleIHomEquiv _ (𝟙_ C ⊗ᵐ m) n
          (moduleIHom (C := C) m n ◁ᵐ (actℓ_ m).hom ≫ moduleIHomEv m n)) ▷ᵐ (𝟙_ C ⊗ᵐ m) ≫
        moduleIHomEv (𝟙_ C ⊗ᵐ m) n =
        moduleIHom (C := C) m n ◁ᵐ (actℓ_ m).hom ≫ moduleIHomEv m n := by
      rw [← moduleIHomEquiv_symm_eq, Equiv.symm_apply_apply]
    have whiskerLeftCompAssoc {X : C} {M₁ M₂ M₃ Z : M}
        (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (k : (X ⊗ᵐ M₃) ⟶ Z) :
        X ◁ᵐ (f ≫ g) ≫ k = X ◁ᵐ f ≫ X ◁ᵐ g ≫ k := by
      have hcomp : X ◁ᵐ (f ≫ g) = X ◁ᵐ f ≫ X ◁ᵐ g := by
        have h' := LeftModuleCategory.actTensorHom_comp (M := M) (𝟙 X) f (𝟙 X) g
        simp [LeftModuleCategory.actTensorHom_def] at h'
        exact h'.symm
      rw [hcomp, assoc]
    rw [h2, ← whiskerLeftCompAssoc, Iso.inv_hom_id,
      LeftModuleCategory.actWhiskerLeft_id, id_comp]
    rfl

/-- Curry equivalence: `(T ⊗ X ⟶ Hom(m, n)) ≃ (T ⟶ Hom(X ⊗ᵐ m, n))`, obtained by
combining the internal Hom adjunction with the action associator. -/
def moduleIHom_curry_equiv (T X : C) (m n : M) :
    (T ⊗ X ⟶ moduleIHom (C := C) m n) ≃ (T ⟶ moduleIHom (C := C) (X ⊗ᵐ m) n) :=
  ((moduleIHomEquiv (T ⊗ X) m n).symm.trans
    (Equiv.mk
      (fun (f : (T ⊗ X) ⊗ᵐ m ⟶ n) => (actμ_ T X m).inv ≫ f)
      (fun (g : T ⊗ᵐ (X ⊗ᵐ m) ⟶ n) => (actμ_ T X m).hom ≫ g)
      (fun f => by simp)
      (fun g => by simp))).trans
    (moduleIHomEquiv T (X ⊗ᵐ m) n)

/-- Tensor equivalence: `(Y ⟶ Hom(X ⊗ᵐ m, n)) ≃ (Y ⟶ Hom(m, n) ⊗ Xᘁ)` when `X` has a
right dual, obtained from `moduleIHom_curry_equiv` and `tensorRightHomEquiv`. -/
def moduleIHom_tensor_equiv (Y X : C) [HasRightDual X] (m n : M) :
    (Y ⟶ moduleIHom (C := C) (X ⊗ᵐ m) n) ≃ (Y ⟶ moduleIHom (C := C) m n ⊗ Xᘁ) :=
  (moduleIHom_curry_equiv Y X m n).symm.trans (tensorRightHomEquiv Y X Xᘁ (moduleIHom m n))

end CategoryTheory
