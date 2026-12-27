module
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Def.v1.Atlas.TensorCategories.code.Lemma_1_51_1
@[expose] public section
open CategoryTheory MonoidalCategory Category


namespace CategoryTheory

universe v u
/-- Data witnessing the existence of a distinguished invertible object in `C`, packaging
a chosen object `distinguished : C` together with isomorphisms `P** ≅ distinguished ⊗ P` for
every projective `P` and a self-isomorphism `distinguished** ≅ distinguished`. This is the
hypothesis structure for Lemma 1.51.1 of EGNO. -/
class HasDistinguishedInvertibleData_1_51 (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] where
  distinguished : C
  doubleDual_iso_tensor : ∀ (P : C) [Projective P],
    Nonempty (doubleDual_1_51 P ≅ distinguished ⊗ P)
  doubleDual_self : Nonempty (doubleDual_1_51 distinguished ≅ distinguished)

end CategoryTheory
