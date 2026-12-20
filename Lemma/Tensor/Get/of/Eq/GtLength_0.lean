import Lemma.Tensor.Eq.is.All_EqGetS.of.GtLength_0
open Tensor


@[path]
private lemma main
  {X Y : Tensor α s}
-- given
  (h_s : s.length > 0)
  (h : X = Y)
  (i : Fin s[0]) :
-- imply
  X.get ⟨i, by apply GtLength.of.GtLength_0 h_s⟩ = Y.get ⟨i, by apply GtLength.of.GtLength_0 h_s⟩ := by
-- proof
  apply All_EqGetS.of.Eq.GtLength_0 h_s h i

@[path]
private lemma ndarray
  {X Y : NDArray α s}
-- given
  (h_s : s.length > 0)
  (h : X = Y)
  (i : Fin s[0]) :
-- imply
  X.get ⟨i, by apply GtLength.of.GtLength_0.ndarray h_s⟩ = Y.get ⟨i, by apply GtLength.of.GtLength_0.ndarray h_s⟩ := by
-- proof
  apply All_EqGetS.of.Eq.GtLength_0.ndarray h_s h i


-- created on 2025-11-06
-- updated on 2026-12-20
