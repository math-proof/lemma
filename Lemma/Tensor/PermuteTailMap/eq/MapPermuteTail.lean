import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.MapData.eq.DataMap
import Lemma.Tensor.RotateMap.eq.MapRotate
import Lemma.Tensor.TensorMap.eq.MapTensor
import Lemma.Vector.MapMap.eq.Map_Comp
open List Tensor Vector


@[path]
private lemma main
-- given
  (X : Tensor α s)
  (d : ℕ)
  (f : α → β):
-- imply
  (X.map f).permuteTail d = (X.permuteTail d).map f := by
-- proof
  simp [Tensor.permuteTail]
  apply Eq.of.EqDataS
  simp [Tensor.map]
  rw [SplitAtMap.eq.MapSplitAt, MapMap.eq.Map_Comp]
  conv_lhs =>
    pattern Function.comp _ _
    ext data
    simp only [Function.comp]
    rw [TensorMap.eq.MapTensor, RotateMap.eq.MapRotate, DataMap.eq.MapData]
  set split := X.data.splitAt (s.length - d)
  set rotateData := fun data => ((⟨data⟩ : Tensor α (s.drop (s.length - d))).rotate (d ⊓ s.length - 1)).data
  have h_map : split.map (fun data => (rotateData data).map f) = (split.map rotateData).map (fun row => row.map f) := by
    ext i
    simp only [List.Vector.get_map]
  have h_lhs : split.map (fun data : List.Vector α (s.drop (s.length - d)).prod => ((⟨data⟩ : Tensor α (s.drop (s.length - d))).rotate (d ⊓ s.length - 1)).data.map f) = (split.map rotateData).map (fun row => row.map f) :=
    Eq.trans (by rfl) h_map
  rw [h_lhs, FlattenMap.eq.MapFlatten]
  rw [MapCast.eq.Cast_Map.of.Eq]
  rw [MulProdS.eq.ProdAppend]

@[path]
private lemma ndarray
-- given
  (X : NDArray α s)
  (d : ℕ)
  (f : α → β) :
-- imply
  (X.map f).permuteTail d = (X.permuteTail d).map f := by
-- proof
  cases X with
  | mk data =>
    let k := s.length - d
    let r := d ⊓ s.length - 1
    let rows : Fin (s.take k).prod → NDArray α (s.drop k) :=
      fun i => ⟨Function.splitAt data k i⟩
    have hprod : (s.take k ++ (s.drop k).rotate r).prod =
        (s.take k).prod * ((s.drop k).rotate r).prod := by
      simp [List.prod_append]
    have hcast {m n : ℕ} (h : m = n) (v : Fin m → α) :
      (cast (congrArg (fun k => Fin k → α) h) v).map f =
        cast (congrArg (fun k => Fin k → β) h) (v.map f) := by
      cases h
      rfl
    have hflatten {m n : ℕ} (v : Fin m → Fin n → α) :
      Function.flatten (v.map (fun row => row.map f)) = (Function.flatten v).map f := by
      funext i
      rfl
    apply congrArg NDArray.mk
    change cast (congrArg (fun n => Fin n → β) hprod.symm)
        (Function.flatten fun i => ((rows i).map f).rotate r |>.data) =
      (cast (congrArg (fun n => Fin n → α) hprod.symm)
        (Function.flatten fun i => (rows i).rotate r |>.data)).map f
    have hrotate (i : Fin (s.take k).prod) :
      ((rows i).map f).rotate r = ((rows i).rotate r).map f :=
      RotateMap.eq.MapRotate.ndarray (rows i) r f
    simp only [hrotate]
    change cast (congrArg (fun n => Fin n → β) hprod.symm)
        (Function.flatten ((fun i => (rows i).rotate r |>.data).map (fun row => row.map f))) =
      (cast (congrArg (fun n => Fin n → α) hprod.symm)
        (Function.flatten (fun i => (rows i).rotate r |>.data))).map f
    rw [hflatten, hcast hprod.symm]


-- created on 2026-08-07
-- updated on 2026-12-13
