module

public import Def.Data.Tensor.Defs
public import Def.Logic.SEq
public import Notation.Logic.HEqual

@[expose] public section

/-- `A ＝ B` for NDArrays is shape-indexed `SEq`: the shapes agree and the arrays are
heterogeneously equal. -/
instance instHEqualNDArray {α : Type u} {s s' : List ℕ} : HEqual (NDArray α s) (NDArray α s') where
  hEqual := SEq (Vector := fun shape => NDArray α shape)
