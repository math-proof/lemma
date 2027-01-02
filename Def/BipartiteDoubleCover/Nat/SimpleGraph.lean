module
public import Def.BipartiteDoubleCover.FinsetFinset.SimpleGraph
@[expose] public section


namespace BipartiteDoubleCover

/-- The number of independent vertex sets of $G$, denoted $i(G)$. -/
def numIndepSets {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] : ℕ :=
  (indepSets G).card

end BipartiteDoubleCover
