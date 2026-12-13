import Def.Data.Tensor.Reshape
import Def.Data.Tensor.Prod
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.RepeatMap.eq.MapRepeat
open Nat Tensor Vector


@[path]
private lemma main
  {s' : List ℕ}
-- given
  (f : α → α → α)
  (h : s.prod ∣ s'.prod)
  (X : Tensor α s)
  (B : Tensor α []) :
-- imply
  (X.map (f · B.data[0])).reshape s' h = (X.reshape s' h).map (f · B.data[0]) := by
-- proof
  apply Eq.of.EqDataS
  unfold Tensor.reshape Tensor.map
  have h_len := EqMulDiv.of.Dvd h
  rw [MapCast.eq.Cast_Map.of.Eq h_len]
  apply congrArg (cast (congrArg (List.Vector α) h_len))
  apply RepeatMap.eq.MapRepeat X.data (f · B.data[0])

@[path]
private lemma ndarray
  {s' : List ℕ}
-- given
  (f : α → α → α)
  (h : s.prod ∣ s'.prod)
  (X : NDArray α s)
  (B : NDArray α []) :
-- imply
  (X.map (f · (B.data ⟨0, by simp⟩))).reshape s' h =
    (X.reshape s' h).map (f · (B.data ⟨0, by simp⟩)) := by
-- proof
  apply congrArg NDArray.mk
  funext i
  simp only [NDArray.reshape, NDArray.map]
  split
  next h0 =>
    exact Fin.elim0 (Fin.cast (zero_dvd_iff.mp (h0 ▸ h)) i)
  next h0 =>
    rfl


-- created on 2026-08-15
-- updated on 2026-12-13
