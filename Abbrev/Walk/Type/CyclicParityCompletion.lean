module
public import Structure.Combinatorics.SimpleGraph.FleischnerStrong.Part3
@[expose] public section


namespace SimpleGraph.Walk

/-- Indices carrying a parity-correcting copy. -/
abbrev ActiveCycleCopy {n : ℕ} [NeZero n] {d : Fin n → ℕ}
    (q : CyclicParityCompletion d) :=
  {i : Fin n // q.copies i = 1}

/-- Edge identities for prescribed copies of edges of a closed walk. -/
abbrev CycleCopyEdge {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) [NeZero c.length]
    {d : Fin c.length → ℕ} (q : CyclicParityCompletion d) : Type :=
  Σ i : Fin c.length, Fin (q.copies i)

end SimpleGraph.Walk
