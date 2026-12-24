import Lemma.Tensor.GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length
open Tensor


@[path]
private lemma main
-- given
  (h_d : s.length > d)
  (h_d₀ : d > 0)
  (h_i : i < s[d])
  (h_j : j < s[0])
  (X : Tensor α s) :
-- imply
  have h_length := Length.eq.Get_0.of.GtLength_0 (by omega) X
  (X.select ⟨d, h_d⟩ ⟨i, by simpa⟩).get ⟨j, by rw [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0 h_d₀ (by simpa) (by simpa)]; simpa⟩ ≃ (X.get ⟨j, by simpa [h_length]⟩).select ⟨d - 1, by grind⟩ ⟨i, by grind⟩ := by
-- proof
  intro h_shape
  cases d with
  | zero =>
    contradiction
  | succ d =>
    apply GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length h_d h_i h_j

@[path]
private lemma ndarray
-- given
  (h_d : s.length > d)
  (h_d₀ : d > 0)
  (h_i : i < s[d])
  (h_j : j < s[0])
  (X : NDArray α s) :
-- imply
  have h_length := Length.eq.Get_0.of.GtLength_0.ndarray (by omega) X
  (X.select ⟨d, h_d⟩ ⟨i, by simpa⟩).get ⟨j, by rw [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0.ndarray h_d₀ (by simpa) (by simpa)]; simpa⟩ ≃ (X.get ⟨j, by simpa [h_length]⟩).select ⟨d - 1, by grind⟩ ⟨i, by grind⟩ := by
-- proof
  intro h_shape
  cases d with
  | zero =>
    contradiction
  | succ d =>
    apply GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length.ndarray h_d h_i h_j


-- created on 2025-11-15
-- updated on 2026-12-23
