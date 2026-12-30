import Lemma.Tensor.Softmax.as.Stack_Softmax.of.LtAdd_1Length
import Lemma.Tensor.Softmax.eq.Zero.of.EqGet_0'0.GtLength_0
import Def.FunctionFin_Tensor.Tensor_Cons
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


-- created on 2025-11-30
-- updated on 2026-12-29
