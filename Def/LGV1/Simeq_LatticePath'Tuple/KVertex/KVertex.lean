module
public import Theorem.LinearAlgebra.Matrix.Determinant.LGV1.Part12
@[expose] public section


namespace LGV1

/-- Equivalence between LGV1.PathTuple and LGV.LatticePath'Tuple -/
noncomputable def pathTupleEquivLatticePath'Tuple {k : ℕ} (A B : kVertex k) :
    PathTuple k A B ≃ LGV.LatticePath'Tuple k A B where
  toFun := pathTupleToLatticePath'Tuple
  invFun := latticePath'TupleToPathTuple
  left_inv := pathTuple_latticePath'Tuple_left_inv
  right_inv := pathTuple_latticePath'Tuple_right_inv

end LGV1
