import Lemma.Tensor.GtLength.of.GtLength_0
import Def.Data.Tensor.Sum
import Lemma.Tensor.Sum_0.eq.Sum_Get
import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
open Tensor

/--
similar to `Tensor.Sum_0.as.SumStack_Get.of.GtLength_0`
-/
@[path, fin, cast, cast.fin]
private lemma main
  [AddCommMonoid α]
-- given
  (h : s.length > 0)
  (X : Tensor α s) :
-- imply
  X.sum 0 ≃ ∑ i : Fin s[0], X[i]'(GtLength.of.GtLength_0 h X i) := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    rw [Sum_0.eq.Sum_Get]
    rfl


-- created on 2025-11-06
