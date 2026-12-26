module
public import Def.StatisticalMechanics.Code.Foundations.FiniteNonnegativeMatrixRate.Part2
@[expose] public section


namespace StatMech

section

variable {α : Type*} [Fintype α] [DecidableEq α]

instance (A : Matrix α α ℝ) (start : α) :
    Nonempty (MatrixPositiveReachableState A start) :=
  ⟨matrixPositiveReachableStart A start⟩

end

end StatMech
