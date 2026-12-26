module
public import Instance.NormedAddCommGroup.Tensor
@[expose] public section


/-- Transport `CompleteSpace` from `Fin s.prod → α` to `Tensor α s`. -/
instance [NormedAddCommGroup α] [CompleteSpace α] : CompleteSpace (Tensor α s) := by
  have he : Isometry (Tensor.equivFinArrow α s : Tensor α s → Fin s.prod → α) :=
    PseudoMetricSpace.isometry_induced _
  exact (completeSpace_congr he.isUniformEmbedding).mpr inferInstance
