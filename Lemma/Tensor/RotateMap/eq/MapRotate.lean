import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Vector.FlattenMap.eq.MapFlatten
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.SplitAtMap.eq.MapSplitAt
import Lemma.Vector.TransposeMap.eq.MapTranspose
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
open List Vector


@[path]
private lemma main
-- given
  (X : Tensor α s)
  (d : ℕ)
  (f : α → β):
-- imply
  (X.map f).rotate d = (X.rotate d).map f := by
-- proof
  simp [Tensor.rotate, Tensor.map]
  rw [SplitAtMap.eq.MapSplitAt]
  rw [TransposeMap.eq.MapTranspose]
  rw [FlattenMap.eq.MapFlatten]
  rw [MapCast.eq.Cast_Map.of.Eq]
  rw [MulProdS.eq.ProdAppend, Rotate.eq.AppendDrop__Take]

@[path]
private lemma ndarray
-- given
  (X : NDArray α s)
  (d : ℕ)
  (f : α → β) :
-- imply
  (X.map f).rotate d = (X.rotate d).map f := by
-- proof
  cases X with
  | mk data =>
    let k := d % s.length
    have hprod : (s.rotate d).prod = (s.drop k).prod * (s.take k).prod := by
      rw [Rotate.eq.AppendDrop__Take s d]
      simp [List.prod_append, k]
    apply congrArg NDArray.mk
    unfold NDArray.map NDArray.rotate Function.transpose
    dsimp only
    simp only [_root_.cast_cast]
    change cast (congrArg (fun n => Fin n → β) hprod.symm)
        (Function.flatten fun j i => Function.splitAt (fun i => f (data i)) k i j) =
      (cast (congrArg (fun n => Fin n → α) hprod.symm)
        (Function.flatten fun j i => Function.splitAt data k i j)).map f
    have h_mapcast {m n : ℕ} (h : m = n) (v : Fin m → α) :
      (cast (congrArg (fun k => Fin k → α) h) v).map f =
        cast (congrArg (fun k => Fin k → β) h) (v.map f) := by
      cases h
      rfl
    rw [h_mapcast hprod.symm]
    rfl


-- created on 2026-08-07
-- updated on 2026-12-11
