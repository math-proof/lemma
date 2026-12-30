module
public import Abbrev.Combinatorics.SimpleGraph.FleischnerStrong.Part4
@[expose] public section


namespace SimpleGraph.Walk

/-- Edge identities in a trail system augmented by arbitrary parity-correcting cycle copies. -/
abbrev AugmentedTrailEdge {V : Type u} {G : SimpleGraph V} {x : V} (c : G.Walk x x)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length]
    {d : Fin c.length → ℕ} (q : CyclicParityCompletion d) :=
  c.TrailSystemEdge cover ⊕ c.CycleCopyEdge q

end SimpleGraph.Walk
