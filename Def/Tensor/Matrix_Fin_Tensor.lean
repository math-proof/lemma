module
public import Instance.Data.Tensor.Tensor
@[expose] public section


/--
Convert a rank-2 [tensor](https://docs.pytorch.org/docs/stable/tensors.html) to a mathlib `Matrix` of scalar tensors.

Mirrors [sympy.Matrix](https://github.com/sympy/sympy/blob/master/sympy/matrices/dense.py#L144).
-/
def Tensor.toMatrix (X : Tensor α [m, n]) : Matrix (Fin m) (Fin n) (Tensor α []) :=
  fun i j => X[i, j]

/--
Convert a flat rank-2 [tensor](https://docs.pytorch.org/docs/stable/tensors.html) to a mathlib `Matrix` of scalar NDArrays,
reading the underlying data directly in row-major order.
-/
def NDArray.toMatrix (X : NDArray α [m, n]) : Matrix (Fin m) (Fin n) (NDArray α []) :=
  fun i j =>
    have h_lt : i.val * n + j.val < [m, n].prod := by
      have h : i.val * n + j.val < (i.val + 1) * n := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left j.isLt _
      have h' : (i.val + 1) * n ≤ m * n :=
        Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
      simpa [List.prod_cons] using Nat.lt_of_lt_of_le h h'
    ⟨fun _ => X.data ⟨i.val * n + j.val, h_lt⟩⟩

/-- Read a rank-two [Torch tensor](https://docs.pytorch.org/docs/stable/tensors.html) as a matrix of scalar tensors. -/
def Torch.Tensor.toMatrix {α : Type _} {m n : ℕ} (X : Torch.Tensor α [m, n]) :
  Matrix (Fin m) (Fin n) (Torch.Tensor α []) :=
  fun i j => ⟨fun _ => X.data (i, j, .unit)⟩
