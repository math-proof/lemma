module
public import Mathlib.Data.Nat.GCD.Basic
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Theorem.Data.List.Mul
public import Def.ListNat.ListNat.ListNat


public section

namespace Tensor

theorem mul_shape_eq (s s' : List ℕ) :
    List.mul_shape s s' =
      (pad1 s (s.length ⊔ s'.length)).zipWith Nat.lcm
        (pad1 s' (s.length ⊔ s'.length)) :=
  rfl

theorem mul_shape_length (s s' : List ℕ) :
    (List.mul_shape s s').length = s.length ⊔ s'.length := by
  simp [List.mul_shape, List.length_zipWith, pad1_length_max, pad1_length_max']


theorem mul_shape_prod_eq_zero_iff (s s' : List ℕ) :
    (List.mul_shape s s').prod = 0 ↔ s.prod = 0 ∨ s'.prod = 0 := by
  rw [mul_shape_eq]
  simp [zipWith_lcm_prod_eq_zero_iff _ _ (pad1_length_eq s s'),
    pad1_prod]

end Tensor
