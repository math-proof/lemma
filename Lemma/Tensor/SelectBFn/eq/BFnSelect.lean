import Lemma.Bool.Cast.of.SEq.Eq
import Lemma.Vector.FlattenMap.eq.MapFlatten
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.MapGetSlice.eq.GetSliceMap
import Lemma.Vector.SplitAtMap.eq.MapSplitAt
import Instance.Data.Tensor.Tensor
open Bool List Tensor Vector


@[path]
private lemma main
  {d : Fin s.length}
-- given
  (f : α → α → α)
  (X : Tensor α s)
  (B : Tensor α [])
  (i : Fin s[d]) :
-- imply
  (X.map (f · B.data[0])).select d i = (X.select d i).map (f · B.data[0]) := by
-- proof
  apply Eq.of.EqDataS
  unfold Tensor.select Tensor.map
  let g := (f · B.data[0])
  let hprod := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp d.isLt i.isLt
  rw [MapCast.eq.Cast_Map.of.Eq hprod]
  apply congrArg (cast (congrArg (List.Vector α) hprod))
  rw [SplitAtMap.eq.MapSplitAt]
  rw [GetSliceMap.eq.MapGetSlice]
  apply FlattenMap.eq.MapFlatten

@[path]
private lemma ndarray
  {d : Fin s.length}
-- given
  (f : α → α → α)
  (X : NDArray α s)
  (B : NDArray α [])
  (i : Fin s[d]) :
-- imply
  (X.map (f · B.data[0])).select d i = (X.select d i).map (f · B.data[0]) := by
-- proof
  apply ndarray_data_injective
  simp only [NDArray.select, NDArray.map]
  let g := (f · B.data[0])
  let sl : Slice := ⟨↑↑i, ↑(s.take (↑d + 1)).prod, ↑s[d]⟩
  let m := sl.length (s.take (↑d + 1)).prod
  have hprod : m * (s.drop (↑d + 1)).prod = (s.eraseIdx ↑d).prod :=
    MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp d.isLt i.isLt
  let slice : Fin (m * (s.drop (↑d + 1)).prod) → α :=
    @Function.flatten m (s.drop (↑d + 1)).prod α
      (@Function.getSliceFin (s.take (↑d + 1)).prod (Fin (s.drop (↑d + 1)).prod → α)
        (Function.splitAt X.data (↑d + 1)) sl)
  change cast (congrArg (fun k => Fin k → α) hprod)
      (@Function.flatten m (s.drop (↑d + 1)).prod α
        (@Function.getSliceFin (s.take (↑d + 1)).prod (Fin (s.drop (↑d + 1)).prod → α)
          (Function.splitAt (g ∘ X.data) (↑d + 1)) sl)) =
    (cast (congrArg (fun k => Fin k → α) hprod) slice).map g
  have h_mapcast (v : Fin (m * (s.drop (↑d + 1)).prod) → α) :
    (cast (congrArg (fun k => Fin k → α) hprod) v).map g =
      cast (congrArg (fun k => Fin k → α) hprod) (v.map g) := by
    apply Bool.Cast.of.SEq.Eq.left (Vector := fun k => Fin k → α)
      (n_a := (s.eraseIdx ↑d).prod)
      (n_b := m * (s.drop (↑d + 1)).prod)
      (n := (s.eraseIdx ↑d).prod) rfl
      (a := (cast (congrArg (fun k => Fin k → α) hprod) v).map g)
      (b := v.map g)
    exact MapCast.as.Map.of.Eq.fun hprod v g
  rw [h_mapcast]
  congr 1


-- created on 2026-08-15
-- updated on 2026-12-11
