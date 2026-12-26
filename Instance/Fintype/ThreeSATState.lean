module
public import Inductive.v1.Atlas.TheoryOfComputation.code.NPCompleteness.Part3
@[expose] public section


namespace CookLevin

/-- `ThreeSATState` is a finite type. -/
instance : Fintype ThreeSATState :=
  ⟨⟨[ThreeSATState.start, ThreeSATState.accept, ThreeSATState.reject], by decide⟩,
    fun x => by cases x <;> simp⟩

end CookLevin
