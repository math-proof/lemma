module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TensorCategories.code.InternalHom.Part4
public section


universe v₁ v₂ u₁ u₂

open CategoryTheory Category MonoidalCategory LeftModCat


/--
[actWhiskerLeft_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/InternalHom.lean)
-/
@[path]
private lemma actWhiskerLeft_comp
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [LeftModuleCategory C M]
  {X : C}
  {M₁ M₂ M₃ : M}
  {f : M₁ ⟶ M₂}
  {g : M₂ ⟶ M₃} :
-- imply
  X ◁ᵐ (f ≫ g) = X ◁ᵐ f ≫ X ◁ᵐ g := by
-- proof
  have h := LeftModuleCategory.actTensorHom_comp (M := M) (𝟙 X) f (𝟙 X) g
  simp [LeftModuleCategory.actTensorHom_def] at h; exact h.symm

/--
[actWhisker_interchange](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/InternalHom.lean)
-/
@[path]
private lemma actWhisker_interchange
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [LeftModuleCategory C M]
  {X₁ X₂ : C}
  {M₁ M₂ : M}
  {f : X₁ ⟶ X₂}
  {g : M₁ ⟶ M₂} :
-- imply
  f ▷ᵐ M₁ ≫ X₂ ◁ᵐ g = X₁ ◁ᵐ g ≫ f ▷ᵐ M₂ := by
-- proof
  have h1 := LeftModuleCategory.actTensorHom_def (M := M) f g
  have h2 := LeftModuleCategory.actTensorHom_comp (M := M) (𝟙 X₁) g f (𝟙 M₂)
  rw [id_comp, comp_id] at h2
  rw [LeftModuleCategory.actTensorHom_def, LeftModuleCategory.actTensorHom_def] at h2
  simp at h2; rw [← h1, ← h2]

/--
[moduleIHomEquiv_natural_right](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/InternalHom.lean)
-/
@[path]
private lemma moduleIHomEquiv_natural_right
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [LeftModuleCategory C M] [HasModuleInternalHom C M]
  {X : C}
  {m₁ m₂ m₂' : M}
  {g : m₂ ⟶ m₂'}
-- given
  (h : X ⊗ᵐ m₁ ⟶ m₂) :
-- imply
  moduleIHomEquiv X m₁ m₂' (h ≫ g) = moduleIHomEquiv X m₁ m₂ h ≫ moduleIHomMapRight m₁ g := by
-- proof
  change moduleIHomEquiv X m₁ m₂' (h ≫ g) =
    moduleIHomEquiv X m₁ m₂ h ≫
      moduleIHomEquiv (moduleIHom (C := C) m₁ m₂) m₁ m₂' (moduleIHomEv m₁ m₂ ≫ g)
  rw [← moduleIHomEquiv_natural]
  have key := moduleIHomEquiv_symm_eq X m₁ m₂ (moduleIHomEquiv X m₁ m₂ h)
  rw [Equiv.symm_apply_apply] at key
  congr 1
  conv_lhs => rw [key]
  rw [assoc]

/--
[moduleIHomRight_preserves_mono_proof](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/InternalHom.lean)
-/
@[path]
private lemma moduleIHomRight_preserves_mono_proof
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [LeftModuleCategory C M] [HasModuleInternalHom C M]
  {m₁ m₂ m₂' : M}
  {f : m₂ ⟶ m₂'}
-- given
  (h : Mono f) :
-- imply
  Mono (moduleIHomMapRight (C := C) m₁ f) := by
-- proof
  constructor
  intro X g₁ g₂ hgg
  apply (moduleIHomEquiv X m₁ m₂).symm.injective
  have hg := moduleIHomEquiv_natural_right (X := X) (m₁ := m₁) (g := f)
    ((moduleIHomEquiv X m₁ m₂).symm g₁)
  rw [Equiv.apply_symm_apply] at hg
  have hh := moduleIHomEquiv_natural_right (X := X) (m₁ := m₁) (g := f)
    ((moduleIHomEquiv X m₁ m₂).symm g₂)
  rw [Equiv.apply_symm_apply] at hh
  apply h.right_cancellation _ _
  apply (moduleIHomEquiv X m₁ m₂').injective
  rw [hg, hh, hgg]

/- In an exact module category, if `f : m₂ ⟶ m₂'` is an epimorphism, then
`moduleIHomMapRight m₁ f` is also an epimorphism (Corollary 2.10.6, exactness in `m₂`). -/

/--
[moduleIHomEquiv_symm_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/InternalHom.lean)
-/
@[path]
private lemma moduleIHomEquiv_symm_eq_eq
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [LeftModuleCategory C M] [HasModuleInternalHom C M]
  {X : C}
  {m n : M}
-- given
  (h : X ⟶ moduleIHom (C := C) m n) :
-- imply
  (moduleIHomEquiv X m n).symm h = h ▷ᵐ m ≫ moduleIHomEv m n := by
-- proof
  apply CategoryTheory.moduleIHomEquiv_symm_eq X m n h

/--
[actWhiskerRight_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/InternalHom.lean)
-/
@[path]
private lemma actWhiskerRight_comp_eq
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [LeftModuleCategory C M]
  {X₁ X₂ X₃ : C}
  {f : X₁ ⟶ X₂}
  {g : X₂ ⟶ X₃}
  {N : M} :
-- imply
  (f ≫ g) ▷ᵐ N = f ▷ᵐ N ≫ g ▷ᵐ N := by
-- proof
  apply CategoryTheory.actWhiskerRight_comp f g N

/--
[moduleIHom_curry_equiv_symm_natural](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/InternalHom.lean)
-/
@[path]
private lemma moduleIHom_curry_equiv_symm_natural_eq
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [LeftModuleCategory C M] [HasModuleInternalHom C M]
  {T₁ T₂ X : C}
  {m n : M}
  {f : T₁ ⟶ T₂}
-- given
  (g : T₂ ⟶ moduleIHom (C := C) (X ⊗ᵐ m) n) :
-- imply
  (moduleIHom_curry_equiv T₁ X m n).symm (f ≫ g) =
    f ▷ X ≫ (moduleIHom_curry_equiv T₂ X m n).symm g := by
-- proof
  apply CategoryTheory.moduleIHom_curry_equiv_symm_natural f g

/--
[moduleIHom_tensor_equiv_natural](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/InternalHom.lean)
-/
@[path]
private lemma moduleIHom_tensor_equiv_natural_eq
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [LeftModuleCategory C M] [HasModuleInternalHom C M]
  {Y₁ Y₂ X : C} [HasRightDual X]
  {m n : M}
  {f : Y₁ ⟶ Y₂}
-- given
  (g : Y₂ ⟶ moduleIHom (C := C) (X ⊗ᵐ m) n) :
-- imply
  moduleIHom_tensor_equiv Y₁ X m n (f ≫ g) = f ≫ moduleIHom_tensor_equiv Y₂ X m n g := by
-- proof
  apply CategoryTheory.moduleIHom_tensor_equiv_natural f g


-- created on 2026-10-23
end
