module
public import Structure.Torch.Tensor.FunctionSize
@[expose] public section

instance instCoeOutTorchTensorEraseZero {α : Type _} {h m d : Nat} :
    CoeOut (Torch.Tensor α ([h, m, d].eraseIdx 0)) (Torch.Tensor α [m, d]) where
  coe X := X
