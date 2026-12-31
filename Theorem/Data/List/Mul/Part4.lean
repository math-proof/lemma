module
public import Mathlib.Data.Nat.GCD.Basic
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Tensor.Tensor_Mul_shape.Tensor


public section

namespace Tensor

theorem get_mul [Mul α] (A : Tensor α s) (B : Tensor α s')
    (h : (List.mul_shape s s').prod ≠ 0)
    (i : Fin (List.mul_shape s s').prod) :
    (A.mul B).data.get i =
      A.data.get ⟨List.wrapFlat (pad1 s (s.length ⊔ s'.length)) (List.mul_shape s s') i.val,
        wrapFlat_lt_src s s' i.val h⟩ *
      B.data.get ⟨List.wrapFlat (pad1 s' (s.length ⊔ s'.length)) (List.mul_shape s s') i.val,
        wrapFlat_lt_src' s s' i.val h⟩ := by
  unfold mul
  rw [dite_eq_right h]
  exact List.Vector.get_ofFn _ _

end Tensor
