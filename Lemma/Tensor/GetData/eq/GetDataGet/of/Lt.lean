import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Tensor.GetData.eq.GetDataGet.of.GtProd.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetData.eq.GetDataGet.of.Lt)
- [fin](?lemma=Tensor.GetData.eq.GetDataGet.of.Lt.fin)
-/
@[path, fin]
private lemma main
-- given
  (h_i : i < n)
  (X : Tensor α [n]) :
-- imply
  have := GtLength.of.GtLength_0 (by grind) X ⟨i, by grind⟩
  X.data[i]'(by simpa) = X[i].data[0] := by
-- proof
  have := GetData.eq.GetDataGet.of.GtProd.GtLength_0 (by simp) (by simpa using h_i) X (i := i)
  grind

@[path]
private lemma ndarray
-- given
  (h_i : i < n)
  (X : NDArray α [n]) :
-- imply
  have := GtLength.of.GtLength_0.ndarray (by grind) X ⟨i, by grind⟩
  X.data ⟨i, by simpa⟩ = (X[i]'(by simpa)).data ⟨0, by simp⟩ := by
-- proof
  have h := GetData.eq.GetDataGet.of.GtProd.GtLength_0.ndarray (by simp) (by simpa using h_i) X (i := i)
  simp only [List.tail_cons, List.prod_nil, Nat.div_one, Nat.mod_one] at h
  convert h
  rfl


-- created on 2025-10-11
-- updated on 2026-12-13
