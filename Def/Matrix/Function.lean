module
public import Def.Function.Type
@[expose] public section


/--
Row sums: `(Matrix.sum₁ A) i = ∑ j, A i j` reduces the last axis, i.e. adds the
columns within each row (py `ReducedSum(A)`, whose default `axis = -1` normalizes
to the last axis). For consistency with `Function.sum` this is the finite-support
sum of each row; contrast `Function.sum A : n → α`, which reduces the first axis
and gives the column sums `j ↦ ∑ᶠ i, A i j`.
-/
noncomputable def Matrix.sum₁ {m n α : Type*} [AddCommMonoid α] (A : Matrix m n α) : m → α :=
  fun i => (A i).sum
