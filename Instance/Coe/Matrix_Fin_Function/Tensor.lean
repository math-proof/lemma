module
public import Instance.Coe.Function_Matrix_Fin.Tensor
@[expose] public section

instance instCoeMatrixOfVectorsTorchTensor {α : Type*} {h m n : ℕ} :
    Coe (Matrix (Fin h) (Fin m) (Fin n → α)) (Torch.Tensor α [h, m, n]) where
  coe A := instCoeBatchMatrixTorchTensor.coe A
