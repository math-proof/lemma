module
public import Def.Combinatorics.SimpleGraph.FleischnerStrong.Part21
public import Abbrev.Walk.Type.CyclicParityCompletion
@[expose] public section


namespace SimpleGraph.Walk

/-- The augmented edge identities remaining after one original/copy pair is deleted. -/
abbrev CutAugmentedTrailEdge {V : Type u} {G : SimpleGraph V} {x : V} (c : G.Walk x x)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (cut : ActiveCycleCopy q) :=
  (c.augmentedTrailMultigraph cover q).ErasedParallelPair
    (c.cycleParallelPair cover q cut.2)

end SimpleGraph.Walk
