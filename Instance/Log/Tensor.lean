module
public import Instance.One.Tensor
public import Class.Analysis.SpecialFunctions.logarithm
@[expose] public section


instance instLogTorchTensor [Log α] : Log (Torch.Tensor α s) where
  zero := ⟨fun _ => 0⟩
  div A B := ⟨fun i => A.data i / B.data i⟩
  log X := ⟨fun i => Log.log (X.data i)⟩
  log_zero := by
    apply congrArg Torch.Tensor.mk
    funext i
    exact Log.log_zero
  log_one := by
    apply congrArg Torch.Tensor.mk
    funext i
    exact Log.log_one
  log_div_self x := by
    apply congrArg Torch.Tensor.mk
    funext i
    exact Log.log_div_self (x.data i)
