module
public import Mathlib
@[expose] public section
open CategoryTheory
open Category MonoidalCategory MonObj


/-- Tensor product over an algebra A: for a right A-module (M, actR) and a left
A-module (N, actL), the object M ⊗_A N is the coequalizer of the two natural maps
M ⊗ A ⊗ N ⇒ M ⊗ N induced by the two actions. -/
noncomputable def CategoryTheory.Definition_2_9_22_TensorOverAlgebra {C : Type*} [Category C]
    [MonoidalCategory C] [Limits.HasCoequalizers C]
    {A M N : C} (actR : M ⊗ A ⟶ M) (actL : A ⊗ N ⟶ N) : C :=
  Limits.coequalizer
    ((α_ M A N).inv ≫ (actR ▷ N))
    (M ◁ actL)
