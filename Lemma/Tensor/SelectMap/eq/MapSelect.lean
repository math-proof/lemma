import Lemma.Bool.Cast.of.SEq.Eq
import Lemma.Vector.FlattenMap.eq.MapFlatten
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.MapGetSlice.eq.GetSliceMap
import Lemma.Vector.SplitAtMap.eq.MapSplitAt
import Instance.Data.Tensor.Tensor
open Bool List Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.SelectMap.eq.MapSelect)
- [comm](?lemma=Tensor.MapSelect.eq.SelectMap)
-/
@[path, comm]
private lemma main
  {f : α → β}
  {d : Fin s.length}
-- given
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.map f).select d i = (X.select d i).map f := by
-- proof
  apply Eq.of.EqDataS
  unfold Tensor.select Tensor.map
  let hprod := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp d.isLt i.isLt
  rw [MapCast.eq.Cast_Map.of.Eq hprod]
  apply congrArg (cast (congrArg (List.Vector β) hprod))
  rw [SplitAtMap.eq.MapSplitAt]
  rw [GetSliceMap.eq.MapGetSlice]
  apply FlattenMap.eq.MapFlatten

@[path, comm]
private lemma ndarray
  {f : α → β}
  {d : Fin s.length}
-- given
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (X.map f).select d i = (X.select d i).map f := by
-- proof
  apply ndarray_data_injective
  simp only [NDArray.select, NDArray.map]
  let sl : Slice := ⟨↑↑i, ↑(s.take (↑d + 1)).prod, ↑s[d]⟩
  let m := sl.length (s.take (↑d + 1)).prod
  have hprod : m * (s.drop (↑d + 1)).prod = (s.eraseIdx ↑d).prod :=
    MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp d.isLt i.isLt
  let slice : Fin (m * (s.drop (↑d + 1)).prod) → α :=
    @Function.flatten m (s.drop (↑d + 1)).prod α
      (@Function.getSliceFin (s.take (↑d + 1)).prod (Fin (s.drop (↑d + 1)).prod → α)
        (Function.splitAt X.data (↑d + 1)) sl)
  change cast (congrArg (fun k => Fin k → β) hprod)
      (@Function.flatten m (s.drop (↑d + 1)).prod β
        (@Function.getSliceFin (s.take (↑d + 1)).prod (Fin (s.drop (↑d + 1)).prod → β)
          (Function.splitAt (f ∘ X.data) (↑d + 1)) sl)) =
    (cast (congrArg (fun k => Fin k → α) hprod) slice).map f
  have h_mapcast (v : Fin (m * (s.drop (↑d + 1)).prod) → α) :
    (cast (congrArg (fun k => Fin k → α) hprod) v).map f =
      cast (congrArg (fun k => Fin k → β) hprod) (v.map f) := by
    apply Bool.Cast.of.SEq.Eq.left (Vector := fun k => Fin k → β)
      (n_a := (s.eraseIdx ↑d).prod)
      (n_b := m * (s.drop (↑d + 1)).prod)
      (n := (s.eraseIdx ↑d).prod) rfl
      (a := (cast (congrArg (fun k => Fin k → α) hprod) v).map f)
      (b := v.map f)
    exact MapCast.as.Map.of.Eq.fun hprod v f
  rw [h_mapcast]
  congr 1


-- created on 2026-08-17
-- updated on 2026-12-11
