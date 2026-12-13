import Lemma.Tensor.MapData.eq.DataMap
import Lemma.Tensor.RotateMap.eq.MapRotate
import Lemma.Tensor.TensorMap.eq.MapTensor
open List Tensor Vector


@[path]
private lemma main
-- given
  (X : Tensor α s)
  (d : ℕ)
  (f : α → β):
-- imply
  (X.map f).permuteHead d = (X.permuteHead d).map f := by
-- proof
  unfold Tensor.permuteHead
  simp
  rw [DataMap.eq.MapData]
  rw [SplitAtMap.eq.MapSplitAt]
  rw [TensorMap.eq.MapTensor]
  rw [RotateMap.eq.MapRotate]
  rw [DataMap.eq.MapData]
  rw [FlattenMap.eq.MapFlatten]
  simp [Tensor.map]
  rw [MapCast.eq.Cast_Map.of.Eq]
  rw [MulProdS.eq.ProdAppend, Rotate.eq.AppendDrop__Take]

@[path]
private lemma ndarray
-- given
  (X : NDArray α s)
  (d : ℕ)
  (f : α → β) :
-- imply
  (X.map f).permuteHead d = (X.permuteHead d).map f := by
-- proof
  cases X with
  | mk data =>
    let rows : NDArray (Fin (s.drop d).prod → α) (s.take d) :=
      ⟨Function.splitAt data d⟩
    have hprod : ((s.take d).rotate 1 ++ s.drop d).prod =
        ((s.take d).rotate 1).prod * (s.drop d).prod := by
      simp [List.prod_append]
    have hcast {m n : ℕ} (h : m = n) (v : Fin m → α) :
      (cast (congrArg (fun k => Fin k → α) h) v).map f =
        cast (congrArg (fun k => Fin k → β) h) (v.map f) := by
      cases h
      rfl
    have hflatten {m n : ℕ} (v : Fin m → Fin n → α) :
      Function.flatten (v.map (fun row => row.map f)) = (Function.flatten v).map f := by
      funext k
      rfl
    apply congrArg NDArray.mk
    change cast (congrArg (fun n => Fin n → β) hprod.symm)
        (Function.flatten ((rows.map (fun v => v.map f)).rotate 1).data) =
      (cast (congrArg (fun n => Fin n → α) hprod.symm)
        (Function.flatten (rows.rotate 1).data)).map f
    rw [RotateMap.eq.MapRotate.ndarray]
    change cast (congrArg (fun n => Fin n → β) hprod.symm)
        (Function.flatten ((rows.rotate 1).data.map (fun v => v.map f))) =
      (cast (congrArg (fun n => Fin n → α) hprod.symm)
        (Function.flatten (rows.rotate 1).data)).map f
    rw [hflatten, hcast hprod.symm]


-- created on 2026-08-07
-- updated on 2026-12-13
