module
public import Inductive.LinearAlgebra.Matrix.Determinant.LGV1
@[expose] public section


namespace LGV1

instance : Fintype LatticeStep where
  elems := {LatticeStep.east, LatticeStep.north}
  complete := by
    rintro ⟨⟩
    · simp [Finset.mem_insert, Finset.mem_singleton]
    · simp [Finset.mem_insert, Finset.mem_singleton]

end LGV1
