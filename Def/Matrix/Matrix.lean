module
public import Def.Function.Function
@[expose] public section


/-- Softmax across each row: the sum over the column index is `1`. -/
noncomputable def Matrix.softmax {m n α : Type*} [Fintype m] [Fintype n] [Exp α]
    (A : Matrix m n α) : Matrix m n α :=
  Matrix.of fun i => (A i).softmax

/-- Softmax down each column: the sum over the row index is `1`. -/
noncomputable def Matrix.softmax₀ {m n α : Type*} [Fintype m] [Fintype n] [Exp α]
    (A : Matrix m n α) : Matrix m n α :=
  Matrix.of fun i => A.exp i / A.exp.sum

/-- Entrywise exponential. `A.exp` is this map: `(A.exp) i j = Exp.exp (A i j)`. -/
noncomputable def Matrix.exp {m n : Type*} {α : Type*} [Exp α]
    (A : Matrix m n α) : Matrix m n α :=
  fun i j => Exp.exp (A i j)

/-- Entrywise logarithm. `A.log` is this map: `(A.log) i j = Log.log (A i j)`. -/
noncomputable def Matrix.log {m n : Type*} {α : Type*} [Log α]
    (A : Matrix m n α) : Matrix m n α :=
  fun i j => Log.log (A i j)
