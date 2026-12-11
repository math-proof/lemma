module

public import Def.Data.Tensor.Defs
public import Def.Logic.SEq
public import Notation.Logic.HEqual

@[expose] public section

/-- `A ＝ B` for tensors is shape-indexed `SEq`: the shapes agree and the tensors are
heterogeneously equal. -/
instance instHEqualTensor {α : Type u} {s s' : List ℕ} : HEqual (Tensor α s) (Tensor α s') where
  hEqual := SEq (Vector := fun shape => Tensor α shape)
