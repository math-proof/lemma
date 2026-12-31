module
public import Abbrev.EdgeIndexedMultigraph.Type.Function_EdgeTransition
@[expose] public section


namespace SimpleGraph.EdgeIndexedMultigraph

/-- Edge identities after every forced transition is compressed to one temporary edge. -/
abbrev CompressedTransitionEdge {V E : Type*} (M : EdgeIndexedMultigraph V E) {T : Type*}
    (transition : T → M.EdgeTransition) :=
  M.UnpairedTransitionEdge transition ⊕ T

end SimpleGraph.EdgeIndexedMultigraph
