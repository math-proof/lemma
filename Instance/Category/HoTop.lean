module
public import Instance.CategoryStruct.Brace
@[expose] public section
open CategoryTheory


namespace HomotopyCategory.HoTop

/-- `HoTop` is a category: composition is associative and the homotopy classes of
identities act as left and right units. -/
instance : Category HoTop.{u₀} where
  id_comp f := by
    induction f using Quotient.ind
    exact congr_arg (⟦·⟧) (ContinuousMap.id_comp _)
  comp_id f := by
    induction f using Quotient.ind
    exact congr_arg (⟦·⟧) (ContinuousMap.comp_id _)
  assoc f g h := by
    induction f using Quotient.ind
    induction g using Quotient.ind
    induction h using Quotient.ind
    exact congr_arg (⟦·⟧) (ContinuousMap.comp_assoc _ _ _)

end HomotopyCategory.HoTop
