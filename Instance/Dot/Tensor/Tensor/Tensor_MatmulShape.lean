module
public import Def.Tensor.Tensor_MatmulShape.Tensor
@[expose] public section


instance {α : Type _} {s s' : List Nat} [Mul α] [Add α] [Zero α] :
    Dot (Tensor α s) (Tensor α s') (Tensor α (List.matmul_shape s s')) :=
  ⟨Tensor.einsum⟩

-- Prefer the specialized vector dot product when both arrays have rank one.
instance (priority := low) {α : Type _} {s s' : List Nat} [Mul α] [Add α] [Zero α] :
    Dot (NDArray α s) (NDArray α s') (NDArray α (List.matmul_shape s s')) :=
  ⟨NDArray.einsum⟩

instance {α : Type _} {s s' : List Nat} [Mul α] [Add α] [Zero α] :
    Dot (Torch.Tensor α s) (Torch.Tensor α s') (Torch.Tensor α (List.matmul_shape s s')) :=
  ⟨Torch.Tensor.einsum⟩
