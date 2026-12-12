import Lemma.Tensor.DataAppend.as.AppendDataS
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData0'0
import Lemma.Vector.EqAppend0S0
import Lemma.Vector.SEq0S.of.Eq
open Bool Tensor Vector


@[path]
private lemma main
  [Zero α]
-- given
  (n m : ℕ)
  (s : List ℕ) :
-- imply
  Tensor.vstack (0 : Tensor α (n :: s)) (0 : Tensor α (m :: s)) = (0 : Tensor α ((n + m) :: s)) := by
-- proof
  apply Eq.of.EqDataS
  simp [EqData0'0]
  rw [DataAppend.eq.Cast_AppendDataS]
  apply EqCast.of.SEq.Eq (by grind)
  simp [EqData0'0]
  erw [EqAppend0S0]
  apply SEq0S.of.Eq
  grind

@[path]
private lemma ndarray
  [Zero α]
-- given
  (n m : ℕ)
  (s : List ℕ) :
-- imply
  NDArray.vstack (0 : NDArray α (n :: s)) (0 : NDArray α (m :: s)) =
    (0 : NDArray α ((n + m) :: s)) := by
-- proof
  change (⟨cast (by simp [Nat.right_distrib])
    (Fin.append (0 : Fin (n * s.prod) → α) (0 : Fin (m * s.prod) → α))⟩ :
      NDArray α ((n + m) :: s)) = 0
  have ha : Fin.append (0 : Fin (n * s.prod) → α) (0 : Fin (m * s.prod) → α) = 0 := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  have hp : ((n + m) :: s).prod = n * s.prod + m * s.prod := by
    simpa [List.prod_cons] using Nat.right_distrib n m s.prod
  have hz {p q : ℕ} (h : p = q) :
    Eq.mp (congrArg (fun r => Fin r → α) h) (0 : Fin p → α) = 0 := by
    subst q
    rfl
  rw [ha]
  exact congrArg NDArray.mk (hz hp.symm)


-- created on 2026-07-12
-- updated on 2026-12-12
