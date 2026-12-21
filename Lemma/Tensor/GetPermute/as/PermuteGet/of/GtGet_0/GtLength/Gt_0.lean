import Lemma.Tensor.GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetPermute.as.PermuteGet.of.GtGet_0.GtLength.Gt_0)
- [cast](?lemma=Tensor.GetPermute.eq.Cast_PermuteGet.of.GtGet_0.GtLength.Gt_0)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {i k : ℕ}
-- given
  (h_pos : i > 0)
  (h_i : i < s.length)
  (h_k : k < s[0])
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  (X.permute ⟨i, by omega⟩ d).get ⟨k, by rwa [LengthPermute.eq.Get_0.of.GtVal_0 (by simpa)]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0]⟩).permute ⟨i - 1, by simp; omega⟩ d := by
-- proof
  have h_sub : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.succ_le_of_lt h_pos)
  have := GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length (i := i - 1) (k := k) (by simpa [h_sub] using h_i) h_k X d
  grind

@[path, cast]
private lemma ndarray
  {s : List ℕ}
  {i k : ℕ}
-- given
  (h_pos : i > 0)
  (h_i : i < s.length)
  (h_k : k < s[0])
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  (X.permute ⟨i, by omega⟩ d).get ⟨k, by rwa [LengthPermute.eq.Get_0.of.GtVal_0.ndarray (by simpa)]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]⟩).permute ⟨i - 1, by simp; omega⟩ d := by
-- proof
  have h_sub : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.succ_le_of_lt h_pos)
  have := GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length.ndarray (i := i - 1) (k := k) (by simpa [h_sub] using h_i) h_k X d
  grind


-- created on 2026-07-04
-- updated on 2026-12-21
