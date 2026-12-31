module

public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.ListNat.ListNat.ListNat
public meta import Lean
public import Instance.Data.Tensor.Tensor
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.Stack.Unexpander
public import Def.Tensor.Unexpander

@[expose] public section

open List Tensor


/--
Identity matrix of size `n x n` as a tensor that mimics the behavior of `torch.eye` or `sympy.Identity`.
- [sympy.Identity](https://github.com/sympy/sympy/blob/master/sympy/matrices/expressions/special.py#L104)
- [torch.eye](https://docs.pytorch.org/docs/stable/generated/torch.eye.html)
-/
def Tensor.eye [AddMonoidWithOne α] [CharZero α] (n : Nat) : Tensor α [n, n] := [i < n] [j < n] (Bool.toNat (i = j))

/-- Same identity matrix as `Tensor.eye`, indexed directly by the flat `NDArray` data. -/
def NDArray.eye [AddMonoidWithOne α] [CharZero α] (n : Nat) : NDArray α [n, n] :=
  ⟨fun k =>
    have hprod : [n, n].prod = n * n := by simp
    let p := (finProdFinEquiv (m := n) (n := n)).symm (Fin.cast hprod k)
    Bool.toNat (p.1 = p.2)⟩

