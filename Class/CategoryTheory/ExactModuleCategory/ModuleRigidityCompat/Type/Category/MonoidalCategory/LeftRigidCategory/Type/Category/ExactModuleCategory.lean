module
public import Mathlib.CategoryTheory.Monoidal.Category
public import Structure.v1.Atlas.TensorCategories.code.ModuleCategory.Part2
public import Abbrev.CategoryTheory.TypeMax.Definition_2_2_1
public import Abbrev.v1.Atlas.TensorCategories.code.FiniteAbelianCategoryDef
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Noetherian
public import Mathlib.RingTheory.Finiteness.Defs
public import Class.v1.Atlas.TensorCategories.code.ExactModuleCategory
public import Class.CategoryTheory.ExactModuleCategory.QuasiFrobeniusProperty.Type.Category
public import Instance.Injective.Type
public import Instance.Projective.Type
@[expose] public section


namespace CategoryTheory.ExactModuleCategory

universe v₁ v₂ v₃ u₁ u₂ u₃
open Category MonoidalCategory LeftModCat Limits
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {M : Type u₂} [Category.{v₂} M] [ExactModuleCategory C M]
/-- Compatibility class providing the adjunction between `P ⊗ -` and `(*P) ⊗ -` on the
module category side of a rigid monoidal action, together with naturality. -/
class ModuleRigidityCompat
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
    (M : Type u₂) [Category.{v₂} M] [ExactModuleCategory C M] where
  modRigidForward : ∀ (P : C) (N A : M), (A ⟶ P ⊗ᵐ N) → ((ᘁP) ⊗ᵐ A ⟶ N)
  modRigidBackward : ∀ (P : C) (N A : M), ((ᘁP) ⊗ᵐ A ⟶ N) → (A ⟶ P ⊗ᵐ N)
  modRigid_left_inv : ∀ (P : C) (N A : M) (g : (ᘁP) ⊗ᵐ A ⟶ N),
    modRigidForward P N A (modRigidBackward P N A g) = g
  modRigid_right_inv : ∀ (P : C) (N A : M) (f : A ⟶ P ⊗ᵐ N),
    modRigidBackward P N A (modRigidForward P N A f) = f
  modRigidForward_natural : ∀ (P : C) (N : M) {A B : M} (e : A ⟶ B) (g : B ⟶ P ⊗ᵐ N),
    modRigidForward P N A (e ≫ g) = ((ᘁP) ◁ᵐ e) ≫ modRigidForward P N B g

end CategoryTheory.ExactModuleCategory
