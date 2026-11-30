module

public import Instance.Data.Tensor.Tensor
public import Instance.Data.Vector.Functions
public import Instance.Data.Fin.Exp
public import Instance.Analysis.SpecialFunctions.Exponential
@[expose] public section

open Tensor


/--
[exp](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.exp.html)
-/
instance [Exp α] : Exp (Tensor α s) where
  exp X := ⟨Exp.exp X.data⟩
  exp_add x y := by
    apply Eq.of.EqDataS
    rw [DataAdd.eq.AddDataS]
    rw [DataMul.eq.MulDataS]
    apply Exp.exp_add
  exp_zero := by
    apply Eq.of.EqDataS
    apply Exp.exp_zero
  exp_neg x := by
    apply Eq.of.EqDataS
    rw [DataNeg.eq.NegData]
    rw [DataInv.eq.InvData]
    apply Exp.exp_neg

instance [Exp α] : Exp (NDArray α s) where
  exp X := ⟨Exp.exp X.data⟩
  exp_add x y := by
    apply congrArg NDArray.mk
    funext i
    exact Exp.exp_add (x.data i) (y.data i)
  exp_zero := by
    apply congrArg NDArray.mk
    funext i
    exact Exp.exp_zero
  exp_neg x := by
    apply congrArg NDArray.mk
    funext i
    exact Exp.exp_neg (x.data i)

instance [NeZero s.prod] [ExpNeZero α] : ExpNeZero (Tensor α s) where
  exp_ne_zero x := by
    intro h_eq
    rw [Eq.is.EqDataS] at h_eq
    simp [EqData0'0] at h_eq
    have h := ExpNeZero.exp_ne_zero x.data
    contradiction

