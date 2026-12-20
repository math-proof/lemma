import Lemma.Nat.GtMul.of.Gt_0.Gt_1
import Lemma.Tensor.SEqRepeat.of.Eq0Get
import Lemma.Tensor.SEqRepeat
open Tensor Nat


@[path]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (h : n * s[d] = s[d])
  (X : Tensor α s) :
-- imply
  X.repeat d n ≃ X := by
-- proof
  if h_n : n = 1 then
    subst h_n
    apply SEqRepeat
  else
    apply SEqRepeat.of.Eq0Get
    if h_n : n = 0 then
      subst h_n
      simp_all
    else
      have h_n : n > 1 := by omega
      by_contra h_d
      rw [mul_comm] at h
      have := GtMul.of.Gt_0.Gt_1 (by omega) h_n (a := s[d])
      omega

@[path]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (h : n * s[d] = s[d])
  (X : NDArray α s) :
-- imply
  X.repeat d n ≃ X := by
-- proof
  if h_n : n = 1 then
    subst h_n
    apply SEqRepeat.ndarray
  else
    apply SEqRepeat.of.Eq0Get.ndarray
    if h_n : n = 0 then
      subst h_n
      simp_all
    else
      have h_n : n > 1 := by omega
      by_contra h_d
      rw [mul_comm] at h
      have := GtMul.of.Gt_0.Gt_1 (by omega) h_n (a := s[d])
      omega


-- created on 2026-01-13
-- updated on 2026-12-20
