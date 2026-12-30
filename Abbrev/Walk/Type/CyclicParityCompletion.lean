module
public import Structure.Combinatorics.SimpleGraph.FleischnerStrong.Part3
@[expose] public section


namespace SimpleGraph.Walk

/-- Indices carrying a parity-correcting copy. -/
abbrev ActiveCycleCopy {n : ℕ} [NeZero n] {d : Fin n → ℕ}
    (q : CyclicParityCompletion d) :=
  {i : Fin n // q.copies i = 1}

end SimpleGraph.Walk
