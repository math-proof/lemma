module
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Def.v1.Atlas.TheoryOfComputation.code.Complexity.Part2
public import Structure.v1.Atlas.TheoryOfComputation.code.Tableau
public import Def.v1.Atlas.TheoryOfComputation.code.NPCompleteness.Part7
public import Inductive.CookLevin.HampathState.start.accept.reject
@[expose] public section


namespace CookLevin

/-- `HampathState` is a finite type. -/
instance : Fintype HampathState :=
  ⟨⟨[HampathState.start, HampathState.accept, HampathState.reject], by decide⟩,
    fun x => by cases x <;> simp⟩

end CookLevin
