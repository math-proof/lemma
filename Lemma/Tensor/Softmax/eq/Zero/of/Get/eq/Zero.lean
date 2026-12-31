import Lemma.Tensor.Softmax.as.Stack_Softmax.of.LtAdd_1Length
import Lemma.Tensor.Softmax.eq.Zero.of.EqGet_0'0.GtLength_0
open Bool Nat Tensor List

@[path]
private lemma main
  [ExpRing α]
-- given
  (h_d : s.length > d)
  (h : s[d] = 0)
  (X : Tensor α s) :
-- imply
  X.softmax d = 0 := by
-- proof
  induction d generalizing s X with
  | zero =>
    apply Softmax.eq.Zero.of.EqGet_0'0.GtLength_0 h_d h
  | succ d ih =>
    apply Eq.of.SEq
    have := Softmax.as.Stack_Softmax.of.LtAdd_1Length h_d X
    apply this.trans
    apply SEq.of.All_SEqGetS.Eq.GtLength_0
    ·
      intro t
      rw [EqGet0_0.fin]
      have get_stack {a : ℕ} {r : List ℕ} (f : Fin a → Tensor α r) (i : Fin a) :
        (Stack a f).get i = f i := EqGetStack.fin f i
      erw [get_stack]
      have hi := Lt_Sub.of.LtAdd h_d
      rw [ih (by simpa) (by simpa)]
      rfl
    ·
      simp
    ·
      apply EqConsGet_0Tail.GtLength_0

@[path]
private lemma ndarray
  [ExpRing α]
-- given
  (h_d : s.length > d)
  (h : s[d] = 0)
  (X : NDArray α s) :
-- imply
  X.softmax d = 0 := by
-- proof
  induction d generalizing s X with
  | zero =>
    apply Softmax.eq.Zero.of.EqGet_0'0.GtLength_0.ndarray h_d h
  | succ d ih =>
    apply Eq.of.SEq
    have := Softmax.as.Stack_Softmax.of.LtAdd_1Length.ndarray h_d X
    apply this.trans
    apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray
    ·
      intro t
      have h₀ (i : Fin (0 : NDArray α s).length) : (0 : NDArray α s).get i = 0 := EqGet0_0.ndarray i
      rw [h₀]
      have get_stack {a : ℕ} {r : List ℕ} (f : Fin a → NDArray α r) (i : Fin a) :
        (NDArray.Stack a f).get i = f[i] := EqGetStack.ndarray f i
      erw [get_stack]
      have hi := Lt_Sub.of.LtAdd h_d
      simp only [GetElem.getElem]
      rw [ih (by simpa) (by simpa)]
      exact SEq.of.Eq rfl
    ·
      simp
    ·
      apply EqConsGet_0Tail.GtLength_0


-- created on 2025-11-30
-- updated on 2026-12-31
