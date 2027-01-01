module
public import Def.LGV1.Simeq_LatticePath'Tuple.KVertex.KVertex
@[expose] public section


namespace LGV1

/-- Full equivalence between LGV1.PathTuple and LGV.PathTuple integerLattice -/
noncomputable def pathTupleEquivLGVPathTuple {k : ℕ} (A B : kVertex k) :
    PathTuple k A B ≃ LGV.PathTuple LGV.integerLattice k A B :=
  (pathTupleEquivLatticePath'Tuple A B).trans (LGV.latticePath'TupleEquiv A B)

end LGV1
