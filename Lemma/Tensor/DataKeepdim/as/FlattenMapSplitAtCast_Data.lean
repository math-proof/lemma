import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.List.MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength
import Lemma.Tensor.DataRepeat.as.FlattenMapSplitAtData
import Lemma.Tensor.DataUnsqueeze.as.Data
import Lemma.Tensor.Keepdim.as.RepeatUnsqueeze
import Lemma.Tensor.SEqDataS.of.SEq
open Bool List Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.DataKeepdim.as.FlattenMapSplitAtCast_Data)
- [cast](?lemma=Tensor.DataKeepdim.eq.Cast_FlattenMapSplitAtCast_Data)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : Tensor α (s.eraseIdx d)) :
-- imply
  X.keepdim.data ≃ (((cast (congrArg (List.Vector α) (Prod.eq.ProdInsertIdx (s.eraseIdx d) d)) X.data).splitAt d).map (·.repeat s[d])).flatten := by
-- proof
  have := Keepdim.as.RepeatUnsqueeze X
  have := SEqDataS.of.SEq this
  apply this.trans
  simp [DataRepeat.eq.Cast_FlattenMapSplitAtData]
  apply SEqCast.of.SEq.Eq
  ·
    simp [Mul_Mul.eq.MulMul.comm]
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
    apply MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength
  ·
    rw [DataUnsqueeze.eq.Cast_Data]

@[path]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : NDArray α (s.eraseIdx d)) :
-- imply
  Function.SEq X.keepdim.data (Function.flatten fun i =>
    Function.repeat
      (Function.splitAt
        (cast (congrArg (fun n => Fin n → α) (Prod.eq.ProdInsertIdx (s.eraseIdx d) d)) X.data) d i) s[d]) := by
-- proof
  have hrepeat := Keepdim.as.RepeatUnsqueeze.ndarray X
  have hdata := SEqDataS.of.SEq.ndarray hrepeat
  have htrans {n m p : ℕ} {a : Fin n → α} {b : Fin m → α} {c : Fin p → α}
    (hab : Function.SEq a b) (hbc : Function.SEq b c) : Function.SEq a c :=
    ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  apply htrans hdata
  simp [NDArray.repeat]
  apply SEqCast.of.SEq.Eq (Vector := fun k => Fin k → α)
  ·
    simp [Mul_Mul.eq.MulMul.comm]
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
    apply MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength
  ·
    rw [Unsqueeze.eq.TensorCast_Data.ndarray]


-- created on 2025-11-29
-- updated on 2026-12-14
