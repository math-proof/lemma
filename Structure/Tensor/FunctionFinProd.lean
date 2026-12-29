module

public import Def.ListNat.Type
public import Structure.Torch.Tensor.FunctionSize

public section

/-- An array indexed by a single flat index in `Fin s.prod`.
Use `Torch.Tensor` for one bounded coordinate per axis. -/
structure NDArray (α : Type _) (s : List Nat) where
  data : Fin s.prod → α
