module
public import Def.Data.Tensor.Tensor
public import Def.Tensor.Tensor_Tail.FinLength
@[expose] public section


instance {α : Type*} {n : ℕ} {s : List ℕ} :
  GetElem (NDArray α (n :: s)) (Fin n) (NDArray α s) (fun _ _ => True) where
  getElem X i _ := X.get i

instance instGetElemTorchTensor {α : Type _} {n : Nat} {s : List Nat} :
    GetElem (Torch.Tensor α (n :: s)) (Fin n) (Torch.Tensor α s) (fun _ _ => True) where
  getElem X i _ := X.get i
