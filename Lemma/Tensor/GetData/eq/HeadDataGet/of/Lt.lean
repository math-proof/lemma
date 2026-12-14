import Lemma.Tensor.GetData.eq.GetDataGet.of.Lt
import Lemma.Vector.Head.eq.Get_0
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.GetData.eq.HeadDataGet.of.Lt)
- [fin](?lemma=Tensor.GetData.eq.HeadDataGet.of.Lt.fin)
-/
@[path, fin]
private lemma main
-- given
  (h_i : i < n)
  (X : Tensor α [n]) :
-- imply
  have := GtLength.of.GtLength_0 (by grind) X ⟨i, by grind⟩
  X.data[i]'(by simpa) = X[i].data.head := by
-- proof
  simp
  erw [Head.eq.Get_0.fin]
  apply GetData.eq.GetDataGet.of.Lt h_i

@[path]
private lemma ndarray
-- given
  (h_i : i < n)
  (X : NDArray α [n]) :
-- imply
  have := GtLength.of.GtLength_0.ndarray (by grind) X ⟨i, by grind⟩
  X.data ⟨i, by simpa⟩ = (X[i]'(by simpa)).data ⟨0, by simp⟩ := by
-- proof
  apply GetData.eq.GetDataGet.of.Lt.ndarray h_i


-- created on 2026-08-08
-- updated on 2026-12-14
