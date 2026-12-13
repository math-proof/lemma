module
public import Def.Matrix.Function
@[expose] public section


@[simp]
theorem Matrix.sum₁_apply [Fintype n] [AddCommMonoid α]
  (A : Matrix m n α) (i : m) : A.sum₁ i = ∑ j, A i j :=
  finsum_eq_sum_of_fintype (A i)
