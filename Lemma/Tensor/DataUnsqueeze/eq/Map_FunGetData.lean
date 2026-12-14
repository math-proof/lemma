import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Bool.SEq.is.EqCast.of.Eq
import Lemma.Nat.Cast.eq.Fin.of.Lt.Eq
import Lemma.Tensor.DataUnsqueeze.as.Data
import Lemma.Vector.EqGetRange
open Bool List Nat Tensor Vector Fin


/--
attribute generated:
- [path](?lemma=Tensor.DataUnsqueeze.eq.Map_FunGetData)
- [fin](?lemma=Tensor.DataUnsqueeze.eq.Map_FunGetData.fin)
-/
@[path, fin]
private lemma main
  {s : List ℕ}
-- given
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  (X.unsqueeze d).data = (List.Vector.range (s.insertIdx d 1).prod).map fun i => X.data[cast (congrArg Fin (ProdInsertIdx.eq.Prod s d)) i] := by
-- proof
  rw [DataUnsqueeze.eq.Cast_Data]
  have h_prod := ProdInsertIdx.eq.Prod s d
  apply EqCast.of.SEq.Eq h_prod.symm
  apply SEq.of.All_EqGetS.Eq.fin h_prod.symm
  intro t
  have h_t := t.isLt
  simp [GetElem.getElem]
  apply congrArg
  simp [EqGetRange.fin]
  apply Fin.eq.Cast.of.Lt.Eq h_prod

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  (X.unsqueeze d).data = fun i : Fin (s.insertIdx d 1).prod =>
    X.data (cast (congrArg Fin (ProdInsertIdx.eq.Prod s d)) i) := by
-- proof
  rw [Unsqueeze.eq.TensorCast_Data.ndarray]
  funext i
  change cast (congrArg (fun n => Fin n → α) (ProdInsertIdx.eq.Prod s d).symm) X.data i = _
  have h_prod := ProdInsertIdx.eq.Prod s d
  have hi : i.val < s.prod := h_prod ▸ i.isLt
  have hcast : ∀ {n m : ℕ} (h : n = m) (v : Fin n → α) (j : Fin m),
      cast (congrArg (fun n => Fin n → α) h) v j = v[Fin.cast h.symm j] := by
    intro n m h
    subst h
    intro v j
    rfl
  rw [hcast h_prod.symm X.data i]
  congr 1
  apply Fin.eq.Cast.of.Lt.Eq h_prod


-- created on 2025-11-27
-- updated on 2026-12-14
