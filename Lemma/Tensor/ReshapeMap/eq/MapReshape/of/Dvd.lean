import Def.Tensor.Tensor.DvdProdS.ListNat
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.RepeatMap.eq.MapRepeat
open Nat Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.ReshapeMap.eq.MapReshape.of.Dvd)
- [comm](?lemma=Tensor.MapReshape.eq.ReshapeMap.of.Dvd)
-/
@[path, comm]
private lemma main
  {s' : List ℕ}
  {f : α → β}
-- given
  (h : s.prod ∣ s'.prod)
  (X : Tensor α s) :
-- imply
  (X.map f).reshape s' h = (X.reshape s' h).map f := by
-- proof
  apply Eq.of.EqDataS
  unfold Tensor.reshape Tensor.map
  have h_len := EqMulDiv.of.Dvd h
  rw [MapCast.eq.Cast_Map.of.Eq h_len]
  apply congrArg (cast (congrArg (List.Vector β) h_len))
  apply RepeatMap.eq.MapRepeat X.data f

@[path, comm]
private lemma ndarray
  {s' : List ℕ}
  {f : α → β}
-- given
  (h : s.prod ∣ s'.prod)
  (X : NDArray α s) :
-- imply
  (X.map f).reshape s' h = (X.reshape s' h).map f := by
-- proof
  apply congrArg NDArray.mk
  funext i
  simp only [NDArray.reshape, NDArray.map]
  split
  next h0 =>
    exact Fin.elim0 (Fin.cast (zero_dvd_iff.mp (h0 ▸ h)) i)
  next h0 =>
    rfl


-- created on 2026-08-16
-- updated on 2026-12-13
