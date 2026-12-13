import Lemma.Tensor.SEqReshapeS.of.SEq.Eq.Dvd
open Tensor Bool


@[path]
private lemma main
  [Mul α] [Zero α] [Add α]
  {A B : Tensor α s}
-- given
  (h_dvd : s.prod ∣ s_A.prod)
  (h_s : s_A = s_B)
  (h : A = B) :
-- imply
  A.reshape s_A h_dvd ≃ B.reshape s_B (by rwa [← h_s]) := by
-- proof
  apply SEqReshapeS.of.SEq.Eq.Dvd _ h_s
  apply SEq.of.Eq h

@[path]
private lemma ndarray
  [Mul α] [Zero α] [Add α]
  {A B : NDArray α s}
-- given
  (h_dvd : s.prod ∣ s_A.prod)
  (h_s : s_A = s_B)
  (h : A = B) :
-- imply
  A.reshape s_A h_dvd ＝ B.reshape s_B (by rwa [← h_s]) := by
-- proof
  apply SEqReshapeS.of.SEq.Eq.Dvd.ndarray _ h_s
  apply SEq.of.Eq h


-- created on 2026-01-12
-- updated on 2026-12-14
