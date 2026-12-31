module
public import Theorem.Analysis.Section_3_5.Part7
@[expose] public section


namespace Chapter3

abbrev SetTheory.Set.Fin_mk [SetTheory] (n m:ℕ) (h: m < n): Fin n := ⟨ m, by rw [mem_Fin]; use m ⟩

end Chapter3
