module
public import Def.GroupoidMultitensor.ProductMatrixGroupVecData.Instances
@[expose] public section
open CategoryTheory


namespace GroupoidMultitensor

/-- Category structure on `ProductMatrixGroupVecData` with componentwise linear maps. -/
@[reducible]
def pmgvCategoryInstance.{w} (k : Type w) [Field k]
    {m : ℕ} (n : Fin m → ℕ)
    (G : (i : Fin m) → Type w)
    [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] :
    Category.{w} (ProductMatrixGroupVecData k n G) where
  Hom V W := ∀ (i : Fin m) (j₁ j₂ : Fin (n i)) (g : G i),
    V.component i j₁ j₂ g →ₗ[k] W.component i j₁ j₂ g
  id V i j₁ j₂ g := LinearMap.id
  comp f h i j₁ j₂ g := (h i j₁ j₂ g).comp (f i j₁ j₂ g)
  id_comp f := by funext i j₁ j₂ g; simp [LinearMap.comp_id]
  comp_id f := by funext i j₁ j₂ g; simp [LinearMap.id_comp]
  assoc f g h := by funext i j₁ j₂ gg; rfl

end GroupoidMultitensor
