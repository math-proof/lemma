module
public import Notation.v1.Atlas.TensorCategories.code.InternalHom
@[expose] public section


namespace CategoryTheory

open Category MonoidalCategory MonObj LeftModCat in
/-- The identity morphism 𝟙_ C₀ → Hom̲(m, m), obtained from the left unitor ctℓ_ m
via the defining adjunction of the internal Hom. -/
def moduleIHomId {C₀ : Type*} [Category C₀] [MonoidalCategory C₀]
    {M₀ : Type*} [Category M₀] [LeftModuleCategory C₀ M₀] [HasModuleInternalHom C₀ M₀]
    (m : M₀) : 𝟙_ C₀ ⟶ moduleIHom (C := C₀) m m :=
  moduleIHomEquiv (𝟙_ C₀) m m (actℓ_ m).hom

end CategoryTheory
