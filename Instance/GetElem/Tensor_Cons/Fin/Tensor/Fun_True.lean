module
public import Def.Data.Tensor.Tensor
@[expose] public section


instance {α : Type*} {n : ℕ} {s : List ℕ} :
  GetElem (NDArray α (n :: s)) (Fin n) (NDArray α s) (fun _ _ => True) where
  getElem X i _ := X.get i
