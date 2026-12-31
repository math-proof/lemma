module
public import Structure.SimpleGraph.Walk.BadCycleIncidence.CycleCoverEdge.Type.InSomeVertexEdge.NotIsGoodCycleCoverEdgeEdge
@[expose] public section


namespace SimpleGraph.Walk

abbrev NontrivialCoverEdge {V : Type*} {G : SimpleGraph V} {S : Set V}
    (p : (G.contractOutside S).square.Walk none none) :=
  {e : CycleCoverEdge p // IsGoodCycleCoverEdge e} ⊕ BadCycleIncidence p

end SimpleGraph.Walk
