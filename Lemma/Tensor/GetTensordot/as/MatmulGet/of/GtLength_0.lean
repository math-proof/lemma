import Lemma.Tensor.GetTensordot.as.MatmulGet.of.GtLengthS
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetTensordot.as.MatmulGet.of.GtLength_0)
- [fin](?lemma=Tensor.GetTensordot.as.MatmulGet.of.GtLength_0.fin)
- [cast](?lemma=Tensor.GetTensordot.eq.Cast_MatmulGet.of.GtLength_0)
- [cast.fin](?lemma=Tensor.GetTensordot.eq.Cast_MatmulGet.of.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : Tensor α (s ++ [m, n]))
  (Y : Tensor α [n, k])
  (i : Fin s[0]) :
-- imply
  let Xi : Tensor α (s.tail ++ [m, n]) := cast (by grind) (X[i]'(GtLength.of.GtLength (by simpa) X ⟨i, by grind⟩ (j := 2)))
  have h_i := GtLength.of.GtLength (by grind [List.broadcast_shape]) (X.tensordot Y (s' := [])) ⟨i, by grind [List.broadcast_shape]⟩ (j := 2)
  (X.tensordot Y)[i] ≃ Xi.matmul (Y.reshape (s.tail ++ [n, k]) (by simp)) (by grind) := by
-- proof
  intro Xi
  simp [Xi]
  simp only [GetElem.getElem]
  have := GetTensordot.as.MatmulGet.of.GtLengthS.fin (by grind) X Y i (s' := [])
  simp at this
  apply this.trans
  apply SEqMatmulS.of.SEq.SEq
  ·
    apply Bool.SEq.of.Eq
    rfl
  ·
    apply SEqReshapeS.of.Eq.Eq.Dvd
    ·
      simp
    ·
      simp

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : NDArray α (s ++ [m, n]))
  (Y : NDArray α [n, k])
  (i : Fin s[0]) :
-- imply
  let Xi : NDArray α (s.tail ++ [m, n]) := cast (by grind) (X[i]'(GtLength.of.GtLength.ndarray (by simpa) X ⟨i, by grind⟩ (j := 2)))
  have := GtLength.of.GtLength.ndarray (by grind [List.broadcast_shape]) (X.tensordot Y (s' := [])) ⟨i, by grind [List.broadcast_shape]⟩ (j := 2)
  (X.tensordot Y)[i] ≃ Xi.matmul (Y.reshape (s.tail ++ [n, k]) (by simp)) (by grind) := by
-- proof
  intro Xi
  simp [Xi]
  simp only [GetElem.getElem]
  have := GetTensordot.as.MatmulGet.of.GtLengthS.ndarray h X Y i (s' := [])
  simp only [GetElem.getElem] at this
  apply this.trans
  apply SEqMatmulS.of.SEq.SEq.ndarray
  ·
    apply Bool.SEq.of.Eq
    rfl
  ·
    apply SEqReshapeS.of.Eq.Eq.Dvd.ndarray
    ·
      simp
    ·
      simp

#ndarray_fin_providers ndarray


-- created on 2026-01-12
-- updated on 2026-12-26
