module
public import Def.Combinatorics.SimpleGraph.FleischnerStrong.Part19
@[expose] public section


namespace SimpleGraph.EdgeIndexedMultigraph

/-- The edge identities left after deleting a parallel pair. -/
abbrev ErasedParallelPair {V E : Type*} (M : EdgeIndexedMultigraph V E) (p : M.ParallelPair) :=
  {e : E // e ∉ Set.range p.edge}

end SimpleGraph.EdgeIndexedMultigraph
