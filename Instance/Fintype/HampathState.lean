module
public import Inductive.v1.Atlas.TheoryOfComputation.code.NPCompleteness.Part5
@[expose] public section


namespace CookLevin

/-- `HampathState` is a finite type. -/
instance : Fintype HampathState :=
  ⟨⟨[HampathState.start, HampathState.accept, HampathState.reject], by decide⟩,
    fun x => by cases x <;> simp⟩

end CookLevin
