import Lemma.Tensor.EqGet0_0
import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.Sum.eq.Stack_Sum
import Lemma.Tensor.Sum.eq.Zero.of.EqGet_0'0.GtLength_0
open Bool List Nat Tensor


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (h_d : s.length > d)
  (h : s[d] = 0)
  (X : Tensor α s) :
-- imply
  X.sum d = 0 := by
-- proof
  induction d generalizing s X with
  | zero =>
    apply Sum.eq.Zero.of.EqGet_0'0.GtLength_0 h_d h
  | succ d ih =>
    match s with
    | [] => simp at h_d
    | s₀ :: s =>
      rw [Sum.eq.Stack_Sum (X := X)]
      apply Eq.of.All_EqGetS
      intro i
      apply Eq.trans (b := X[i].sum d)
      ·
        exact EqGetStack.fin (f := fun j : Fin s₀ => X[j].sum d) i
      ·
        apply Eq.trans (b := (0 : Tensor α (s.eraseIdx d)))
        ·
          apply ih
          · simpa using h
          · simpa using h_d
        ·
          symm
          exact EqGet0_0.fin (α := α) (s := s₀ :: s.eraseIdx d) i

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (h_d : s.length > d)
  (h : s[d] = 0)
  (X : NDArray α s) :
-- imply
  X.sum d = 0 := by
-- proof
  induction d generalizing s X with
  | zero =>
    apply Sum.eq.Zero.of.EqGet_0'0.GtLength_0.ndarray h_d h
  | succ d ih =>
    match s with
    | [] => simp at h_d
    | s₀ :: s =>
      rw [Sum.eq.Stack_Sum.ndarray (X := X)]
      apply Eq.of.All_EqGetS.ndarray
      intro i
      apply Eq.trans (b := X[i].sum d)
      ·
        exact EqGetStack.ndarray (f := fun j : Fin s₀ => X[j].sum d) i
      ·
        apply Eq.trans (b := (0 : NDArray α (s.eraseIdx d)))
        ·
          apply ih
          · simpa using h
          · simpa using h_d
        ·
          symm
          exact EqGet0_0.ndarray (α := α) (s := s₀ :: s.eraseIdx d) i


-- created on 2025-11-15
-- updated on 2026-12-23
