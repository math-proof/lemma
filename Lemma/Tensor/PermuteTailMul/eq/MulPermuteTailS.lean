import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Tensor.RotateMul.eq.MulRotateS
import Lemma.Vector.MapMul.eq.MulMapS.of.All_Eq_Mul
open List Tensor Vector


@[path]
private lemma main
  [Mul α]
-- given
  (A B : Tensor α s)
  (d : ℕ) :
-- imply
  (A * B).permuteTail d = A.permuteTail d * B.permuteTail d := by
-- proof
  simp [Tensor.permuteTail]
  apply Eq.of.EqDataS
  simp [DataMul.eq.MulDataS]
  rw [SplitAtMul.eq.MulSplitAtS]
  rw [MapMul.eq.MulMapS.of.All_Eq_Mul]
  ·
    rw [FlattenMul.eq.MulFlattenS]
    rw [@Vector.Cast_Mul.eq.MulCastS.of.Eq]
    rw [ProdAppend.eq.MulProdS]
  ·
    intro a b
    rw [TensorMul.eq.MulTensorS]
    rw [RotateMul.eq.MulRotateS]
    simp [DataMul.eq.MulDataS]

@[path]
private lemma ndarray
  [Mul α]
-- given
  (A B : NDArray α s)
  (d : ℕ) :
-- imply
  (A * B).permuteTail d = A.permuteTail d * B.permuteTail d := by
-- proof
  let k := s.length - d
  let r := d ⊓ s.length - 1
  have hprod : (s.take k ++ (s.drop k).rotate r).prod =
      (s.take k).prod * ((s.drop k).rotate r).prod := by
    simp [List.prod_append]
  have hcast {m n : ℕ} (h : m = n) (a b : Fin m → α) :
    cast (congrArg (fun q => Fin q → α) h) (a * b) =
      cast (congrArg (fun q => Fin q → α) h) a *
      cast (congrArg (fun q => Fin q → α) h) b := by
    cases h
    rfl
  have hflatten {m n : ℕ} (a b : Fin m → Fin n → α) :
    Function.flatten (fun i => a i * b i) =
      Function.flatten a * Function.flatten b := by
    funext q
    rfl
  have hrow (i : Fin (s.take k).prod) :
    (NDArray.rotate (X := ⟨Function.splitAt (A * B).data k i⟩) r).data =
      (NDArray.rotate (X := ⟨Function.splitAt A.data k i⟩) r).data *
      (NDArray.rotate (X := ⟨Function.splitAt B.data k i⟩) r).data := by
    have hrows : (⟨Function.splitAt (A * B).data k i⟩ : NDArray α (s.drop k)) =
        ⟨Function.splitAt A.data k i⟩ * ⟨Function.splitAt B.data k i⟩ := rfl
    rw [hrows]
    exact congrArg NDArray.data
      (RotateMul.eq.MulRotateS.ndarray _ _ r)
  apply congrArg NDArray.mk
  change cast (congrArg (fun q => Fin q → α) hprod.symm)
      (Function.flatten fun i =>
        (NDArray.rotate (X := ⟨Function.splitAt (A * B).data k i⟩) r).data) =
    cast (congrArg (fun q => Fin q → α) hprod.symm)
      (Function.flatten fun i =>
        (NDArray.rotate (X := ⟨Function.splitAt A.data k i⟩) r).data) *
    cast (congrArg (fun q => Fin q → α) hprod.symm)
      (Function.flatten fun i =>
        (NDArray.rotate (X := ⟨Function.splitAt B.data k i⟩) r).data)
  simp only [hrow]
  rw [hflatten
    (fun i => (NDArray.rotate
      (X := ⟨Function.splitAt A.data k i⟩) r).data)
    (fun i => (NDArray.rotate
      (X := ⟨Function.splitAt B.data k i⟩) r).data)]
  rw [hcast hprod.symm]


-- created on 2025-12-03
-- updated on 2026-12-17
