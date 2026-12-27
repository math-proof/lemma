module
public import Structure.Analysis.Section_2_epilogue
@[expose] public section


namespace PeanoAxioms

/-- One can map the Mathlib natural numbers into any other structure obeying the Peano axioms. -/
abbrev natCast (P : PeanoAxioms) : ℕ → P.Nat :=
  Nat.rec P.zero (fun _ r ↦ P.succ r)

end PeanoAxioms
