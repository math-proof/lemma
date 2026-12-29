module
public import Def.ListNat.Type
@[expose] public section


namespace Torch

/-- A tensor indexed by one bounded coordinate per axis.
For shape `[m, n]`, the entry at row `i` and column `j` is
`x.data (i, j, PUnit.unit)`. A scalar has shape `[]` and one coordinate. -/
structure Tensor (α : Type _) (s : List Nat) where
  data : List.Size s → α

end Torch
