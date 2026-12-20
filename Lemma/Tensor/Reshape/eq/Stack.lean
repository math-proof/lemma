import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.GetReshape.as.Reshape.of.GtLength_0
import Lemma.Tensor.SEqReshape.of.Eq
open Bool Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Reshape.eq.Stack)
- [comm](?lemma=Tensor.Stack.eq.Reshape)
-/
@[path, comm]
private lemma main
-- given
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  X.reshape (n :: s) (by simp) = [_ < n] X := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  apply Eq.of.SEq
  exact (GetReshape.as.Reshape.of.GtLength_0 (s' := [n]) (by simp) X i).trans
    ((SEqReshape.of.Eq (s' := s) rfl X).trans (SEq.of.Eq (EqGetStack (fun _ : Fin n => X) i).symm))

@[path, comm]
private lemma ndarray
-- given
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  X.reshape (n :: s) (by simp) = [_ : n] X := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.SEq
  exact (GetReshape.as.Reshape.of.GtLength_0.ndarray (s' := [n]) (by simp) X i).trans
    ((SEqReshape.of.Eq.ndarray (s' := s) rfl X).trans
      (SEq.of.Eq (EqGetStack.ndarray (fun _ : Fin n => X) i).symm))


-- created on 2026-09-02
-- updated on 2026-12-21
