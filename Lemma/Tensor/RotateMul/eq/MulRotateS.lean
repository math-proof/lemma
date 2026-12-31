import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Tensor.TensorMul.eq.MulTensorS
import Lemma.Vector.Cast_Mul.eq.MulCastS.of.Eq
import Lemma.Vector.FlattenMul.eq.MulFlattenS
import Lemma.Vector.SplitAtMul.eq.MulSplitAtS
import Lemma.Vector.TransposeMul.eq.MulTransposeS
open List Tensor Vector


@[path]
private lemma main
  [Mul α]
-- given
  (A B : Tensor α s)
  (i : ℕ) :
-- imply
  (A * B).rotate i = A.rotate i * B.rotate i := by
-- proof
  simp [Tensor.rotate]
  simp [DataMul.eq.MulDataS]
  rw [SplitAtMul.eq.MulSplitAtS]
  rw [TransposeMul.eq.MulTransposeS]
  rw [FlattenMul.eq.MulFlattenS]
  rw [@Vector.Cast_Mul.eq.MulCastS.of.Eq]
  ·
    rw [TensorMul.eq.MulTensorS]
  ·
    rw [MulProdS.eq.ProdAppend]
    rw [Rotate.eq.AppendDrop__Take]

@[path]
private lemma ndarray
  [Mul α]
-- given
  (A B : NDArray α s)
  (i : ℕ) :
-- imply
  (A * B).rotate i = A.rotate i * B.rotate i := by
-- proof
  let k := i % s.length
  have hprod : (s.rotate i).prod = (s.drop k).prod * (s.take k).prod := by
    rw [Rotate.eq.AppendDrop__Take s i]
    simp [List.prod_append, k]
  apply congrArg NDArray.mk
  unfold NDArray.rotate Function.transpose
  dsimp only
  simp only [_root_.cast_cast]
  change cast (congrArg (fun n => Fin n → α) hprod.symm)
      (Function.flatten fun j l => Function.splitAt (A.data * B.data) k l j) =
    cast (congrArg (fun n => Fin n → α) hprod.symm)
      (Function.flatten fun j l => Function.splitAt A.data k l j) *
    cast (congrArg (fun n => Fin n → α) hprod.symm)
      (Function.flatten fun j l => Function.splitAt B.data k l j)
  have hmulcast {m n : ℕ} (h : m = n) (a b : Fin m → α) :
    cast (congrArg (fun k => Fin k → α) h) (a * b) =
      cast (congrArg (fun k => Fin k → α) h) a *
      cast (congrArg (fun k => Fin k → α) h) b := by
    cases h
    rfl
  rw [← hmulcast hprod.symm]
  rfl


-- created on 2025-12-03
-- updated on 2026-12-15
