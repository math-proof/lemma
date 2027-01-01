module
public import Def.Tensor.Tensor
public import Instance.Data.Tensor.IsClose
@[expose] public section

instance instXEqTorchTensor {α : Type*} {s : List Nat} [XEq α] : XEq (Torch.Tensor α s) where
  r A B := A.toNDArray ≈ B.toNDArray
  iseqv := {
    refl A := by simp
    symm {A B} h := h.symm
    trans {A B C} h₁ h₂ := h₁.trans h₂
  }
