module
public import Instance.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Chapter10.ShearerCovering
@[expose] public section


namespace BipartiteDoubleCover

/-- The finset of all independent vertex sets of $G$. -/
def indepSets {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] : Finset (Finset W) :=
  Finset.univ.filter (IsIndepFinset G)

end BipartiteDoubleCover
