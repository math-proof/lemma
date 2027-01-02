module
public import Structure.v1.Atlas.TensorCategories.code.GroupoidMultitensor
@[expose] public section
open CategoryTheory


namespace GroupoidMultitensor

/-- Bridge from a Mathlib `Groupoid` instance with finite Hom sets to `FiniteGroupoidData`. -/
noncomputable def fromMathlibGroupoid.{u, v} (X : Type u) [Fintype X] [DecidableEq X]
    [CategoryTheory.Groupoid X]
    [∀ (x y : X), Fintype (x ⟶ y)]
    [∀ (x y : X), DecidableEq (x ⟶ y)] :
    FiniteGroupoidData.{u, max u v} where
  Obj := X
  Mor := Σ (p : X × X), (p.1 ⟶ p.2)
  finObj := inferInstance
  finMor := inferInstance
  decEqObj := inferInstance
  decEqMor := inferInstance
  src := fun g => g.1.1
  tgt := fun g => g.1.2
  comp := fun g h p => by
    refine ⟨(g.1.1, h.1.2), ?_⟩
    have : g.1.2 = h.1.1 := p
    exact g.2 ≫ (this ▸ h.2)
  id := fun x => ⟨(x, x), 𝟙 x⟩
  inv := fun g => ⟨(g.1.2, g.1.1), CategoryTheory.Groupoid.inv g.2⟩
  src_id := fun _ => rfl
  tgt_id := fun _ => rfl
  src_comp := fun _ _ _ => rfl
  tgt_comp := fun _ _ _ => rfl
  src_inv := fun _ => rfl
  tgt_inv := fun _ => rfl

end GroupoidMultitensor
