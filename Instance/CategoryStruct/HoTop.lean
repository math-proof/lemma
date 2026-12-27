module
public import Instance.TopologicalSpace.Type
@[expose] public section
open CategoryTheory


namespace HomotopyCategory.HoTop

/-- Categorical data on `HoTop`: morphisms `X ⟶ Y` are homotopy classes of continuous
maps, identities are the classes of `id`, and composition is induced from composition
of representatives (well-defined because homotopy is compatible with composition). -/
instance : CategoryStruct HoTop.{u₀} where
  Hom X Y := Quotient (homotopicSetoid X Y)
  id X := ⟦ContinuousMap.id X⟧
  comp := Quotient.map₂ (fun f g => g.comp f)
    (fun _ _ hf _ _ hg => hg.comp hf)

end HomotopyCategory.HoTop
