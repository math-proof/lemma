module
public import Def.Combinatorics.SimpleGraph.FleischnerStrong.Part15
@[expose] public section


namespace SimpleGraph.EdgeIndexedMultigraph

/-- Original edges not consumed by a forced transition. -/
abbrev UnpairedTransitionEdge {V E : Type*} (M : EdgeIndexedMultigraph V E) {T : Type*}
    (transition : T → M.EdgeTransition) :=
  {e : E // e ∉ Set.range (M.transitionEdge transition)}

end SimpleGraph.EdgeIndexedMultigraph
