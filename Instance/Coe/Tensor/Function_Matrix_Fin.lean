module
public import Def.Data.Tensor.Tensor
public import Def.Tensor.Tensor_Tail.FinLength
public import Instance.Coe.Tensor.Matrix_Fin
@[expose] public section


/-- View a rank-three array as a batch of matrices indexed by its first axis. -/
instance {α : Type*} {b m n : ℕ} :
  Coe (NDArray α [b, m, n]) (Fin b → Matrix (Fin m) (Fin n) α) where
  coe X i := Matrix.of fun j k => (((X.get i).get j).get k).item

/-- View a rank-three tensor as a batch of matrices indexed by its first axis. -/
instance instCoeTorchTensorBatchMatrix {α : Type _} {b m n : Nat} :
    Coe (Torch.Tensor α [b, m, n]) (Fin b → Matrix (Fin m) (Fin n) α) where
  coe X i := Matrix.of fun j k => (((X.get i).get j).get k).item
