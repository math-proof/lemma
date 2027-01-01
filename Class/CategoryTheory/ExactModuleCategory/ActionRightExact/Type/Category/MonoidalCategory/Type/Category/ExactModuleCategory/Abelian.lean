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
public import Theorem.v1.Atlas.TensorCategories.code.ExactModuleCategory
public import Instance.Projective.LeftDualP
@[expose] public section


namespace CategoryTheory.ExactModuleCategory

universe v₁ v₂ v₃ u₁ u₂ u₃
open Category MonoidalCategory LeftModCat Limits
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {M : Type u₂} [Category.{v₂} M] [ExactModuleCategory C M]
/-- `ActionRightExact` asserts that whiskering by a projective `Q ∈ C` on the left of
the module action preserves short exact sequences. -/
class ActionRightExact
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v₂} M] [ExactModuleCategory C M] [Abelian M] where
  actWhiskerLeft_comp_cokernel_zero :
    ∀ (Q : C) [Projective Q] {A B : M} (e : A ⟶ B) [Mono e],
      Q ◁ᵐ e ≫ Q ◁ᵐ (cokernel.π e) = 0
  actWhiskerLeft_shortExact :
    ∀ (Q : C) [Projective Q] {A B : M} (e : A ⟶ B) [Mono e],
      (ShortComplex.mk (Q ◁ᵐ e) (Q ◁ᵐ (cokernel.π e))
        (actWhiskerLeft_comp_cokernel_zero Q e)).ShortExact

end CategoryTheory.ExactModuleCategory
