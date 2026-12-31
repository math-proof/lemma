module
public import Theorem.Analysis.Section_3_5.Part7
@[expose] public section


namespace Chapter3

abbrev SetTheory.Set.Fin_embed [SetTheory] (n N:ℕ) (h: n ≤ N) (i: Fin n) : Fin N := ⟨ i.val, by
  have := i.property; rw [mem_Fin] at *; grind
⟩

end Chapter3
