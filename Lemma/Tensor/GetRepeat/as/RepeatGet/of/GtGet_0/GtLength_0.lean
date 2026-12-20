import Lemma.Tensor.GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0
import Lemma.Tensor.LengthRepeat.eq.Get_0.of.GtVal_0
open Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetRepeat.as.RepeatGet.of.GtGet_0.GtLength_0)
- [fin](?lemma=Tensor.GetRepeat.as.RepeatGet.of.GtGet_0.GtLength_0.fin)
- [cast](?lemma=Tensor.GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtLength_0)
- [cast.fin](?lemma=Tensor.GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (X : Tensor α s)
  (n : ℕ)
  (d : Fin s.tail.length) :
-- imply
  have := d.isLt
  have : i < (X.repeat ⟨d + 1, by apply LtAdd.of.Lt_Sub; simp_all⟩ n).length := by
    rwa [LengthRepeat.eq.Get_0.of.GtVal_0]
    simp
  have : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0]
  (X.repeat ⟨d + 1, by grind⟩ n)[i] ≃ X[i].repeat d n := by
-- proof
  have := h_s
  have := GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0 (by grind) h_i X n (d := ⟨d + 1, by grind⟩)
  simp_all

@[path, cast]
private lemma ndarray
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (X : NDArray α s)
  (n : ℕ)
  (d : Fin s.tail.length) :
-- imply
  have := d.isLt
  have : i < (X.repeat ⟨d + 1, by apply LtAdd.of.Lt_Sub; simp_all⟩ n).length := by
    rwa [LengthRepeat.eq.Get_0.of.GtVal_0.ndarray]
    simp
  have : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]
  (X.repeat ⟨d + 1, by grind⟩ n)[i] ≃ X[i].repeat d n := by
-- proof
  have := h_s
  have := GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0.ndarray (by grind) h_i X n (d := ⟨d + 1, by grind⟩)
  simp_all


-- created on 2026-01-13
-- updated on 2026-12-20
