module

public import Def.Data.Tensor.Defs.Part4
public import Def.Analysis.SpecialFunctions.TensorFunctions
public import Syntax.Data.Tensor.Stack

@[expose] public section

open List Tensor


/--
Identity matrix of size `n x n` as a tensor that mimics the behavior of `torch.eye` or `sympy.Identity`.
- [sympy.Identity](https://github.com/sympy/sympy/blob/master/sympy/matrices/expressions/special.py#L104)
- [torch.eye](https://docs.pytorch.org/docs/stable/generated/torch.eye.html)
-/
def Tensor.eye [AddMonoidWithOne α] [CharZero α] (n : Nat) : Tensor α [n, n] := [i < n] [j < n] (KroneckerDelta i j)

/-- Same identity matrix as `Tensor.eye`, indexed directly by the flat `NDArray` data. -/
def NDArray.eye [AddMonoidWithOne α] [CharZero α] (n : Nat) : NDArray α [n, n] :=
  ⟨fun k =>
    have hprod : [n, n].prod = n * n := by simp
    let p := (finProdFinEquiv (m := n) (n := n)).symm (Fin.cast hprod k)
    KroneckerDelta p.1 p.2⟩

