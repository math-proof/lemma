module
public import Def.Data.Tensor.Tensor
@[expose] public section


/-- View a rank-three array as a batch of matrices indexed by its first axis. -/
instance {α : Type*} {b m n : ℕ} :
  Coe (NDArray α [b, m, n]) (Fin b → Matrix (Fin m) (Fin n) α) where
  coe X i := Matrix.of fun j k => (((X.get i).get j).get k).item
