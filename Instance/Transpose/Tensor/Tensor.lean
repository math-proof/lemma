module
public import Class.Transpose
public import Structure.Torch.Tensor.FunctionSize
@[expose] public section

instance instTransposeTorchTensor4 {α : Type _} {a b c d : Nat} :
    Transpose (Torch.Tensor α [a, b, c, d]) (Torch.Tensor α [a, b, d, c]) where
  transpose X := ⟨fun (i, j, k, l, u) => X.data (i, j, l, k, u)⟩
