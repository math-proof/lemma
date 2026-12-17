import Lemma.Tensor.RotateMul.eq.MulRotateS
open List Tensor Vector


@[path]
private lemma main
  [Mul α]
-- given
  (A B : Tensor α s)
  (d : ℕ) :
-- imply
  (A * B).permuteHead d = A.permuteHead d * B.permuteHead d := by
-- proof
  simp [Tensor.permuteHead]
  apply Eq.of.EqDataS
  simp [DataMul.eq.MulDataS]
  rw [SplitAtMul.eq.MulSplitAtS]
  rw [TensorMul.eq.MulTensorS]
  rw [RotateMul.eq.MulRotateS]
  simp [DataMul.eq.MulDataS]
  rw [FlattenMul.eq.MulFlattenS]
  rw [@Vector.Cast_Mul.eq.MulCastS.of.Eq]
  rw [ProdAppend.eq.MulProdS]

@[path]
private lemma ndarray
  [Mul α]
-- given
  (A B : NDArray α s)
  (d : ℕ) :
-- imply
  (A * B).permuteHead d = A.permuteHead d * B.permuteHead d := by
-- proof
  let rowsA : NDArray (Fin (s.drop d).prod → α) (s.take d) :=
    ⟨Function.splitAt A.data d⟩
  let rowsB : NDArray (Fin (s.drop d).prod → α) (s.take d) :=
    ⟨Function.splitAt B.data d⟩
  have hprod : ((s.take d).rotate 1 ++ s.drop d).prod =
      ((s.take d).rotate 1).prod * (s.drop d).prod := by
    simp [List.prod_append]
  have hcast {m n : ℕ} (h : m = n) (a b : Fin m → α) :
    cast (congrArg (fun k => Fin k → α) h) (a * b) =
      cast (congrArg (fun k => Fin k → α) h) a *
      cast (congrArg (fun k => Fin k → α) h) b := by
    cases h
    rfl
  have hflatten {m n : ℕ} (a b : Fin m → Fin n → α) :
    Function.flatten (a * b) = Function.flatten a * Function.flatten b := by
    funext k
    rfl
  apply congrArg NDArray.mk
  change cast (congrArg (fun n => Fin n → α) hprod.symm)
      (Function.flatten ((rowsA * rowsB).rotate 1).data) =
    cast (congrArg (fun n => Fin n → α) hprod.symm)
      (Function.flatten (rowsA.rotate 1).data) *
    cast (congrArg (fun n => Fin n → α) hprod.symm)
      (Function.flatten (rowsB.rotate 1).data)
  rw [RotateMul.eq.MulRotateS.ndarray rowsA rowsB 1]
  change cast (congrArg (fun n => Fin n → α) hprod.symm)
      (Function.flatten ((rowsA.rotate 1).data * (rowsB.rotate 1).data)) = _
  rw [hflatten, hcast hprod.symm]


-- created on 2025-12-02
-- updated on 2026-12-17
