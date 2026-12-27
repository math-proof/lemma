module
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Def.v1.Atlas.TheoryOfComputation.code.Complexity.Part2
public import Structure.v1.Atlas.TheoryOfComputation.code.Tableau
public import Def.v1.Atlas.TheoryOfComputation.code.NPCompleteness.Part3
public import Inductive.CookLevin.ThreeSATState.start.accept.reject
@[expose] public section


namespace CookLevin

/-- `ThreeSATState` is a finite type. -/
instance : Fintype ThreeSATState :=
  ⟨⟨[ThreeSATState.start, ThreeSATState.accept, ThreeSATState.reject], by decide⟩,
    fun x => by cases x <;> simp⟩

end CookLevin
