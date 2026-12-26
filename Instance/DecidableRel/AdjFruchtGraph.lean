module
public import Def.Combinatorics.SimpleGraph.Frucht
@[expose] public section


namespace MathlibExt.Combinatorics.SimpleGraph.FruchtWanted

noncomputable instance fruchtGraphDec (N : ℕ) {G : Type*} [Group G] [DecidableEq G]
    [Fintype G] (e : G ≃ Fin N) : DecidableRel (fruchtGraph N e).Adj :=
  Classical.decRel _

end MathlibExt.Combinatorics.SimpleGraph.FruchtWanted
