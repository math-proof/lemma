import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Instance.Data.Tensor.Tensor
import Lemma.Tensor.GtLength.of.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetCast.as.Get.of.Eq.GtLength_0)
- [fin](?lemma=Tensor.GetCast.as.Get.of.Eq.GtLength_0)
- [cast](?lemma=Tensor.GetCast.as.Get.of.Eq.GtLength_0)
- [cast.fin](?lemma=Tensor.GetCast.as.Get.of.Eq.GtLength_0)
-/
@[path, fin, cast, cast.fin]
private lemma main
  {s s' : List ℕ}
-- given
  (h₀ : s.length > 0)
  (h₁ : s = s')
  (X : Tensor α s)
  (i : Fin s[0]) :
-- imply
  have h := congrArg (Tensor α) h₁
  have := GtLength.of.GtLength_0 h₀ X i
  have := GtLength.of.GtLength_0 (h₁ ▸ h₀) (cast h X) ⟨i, by grind⟩
  (cast h X)[i] ≃ X[i] := by
-- proof
  aesop

@[path, fin, cast, cast.fin]
private lemma right
  {s : List ℕ}
-- given
  (h₀ : s'.length > 0)
  (h₁ : s = s')
  (X : Tensor α s)
  (i : Fin s'[0]) :
-- imply
  have X' := cast (congrArg (Tensor α) h₁) X
  have := GtLength.of.GtLength_0 h₀ X' i
  have := GtLength.of.GtLength_0 (h₁ ▸ h₀) X ⟨i, by grind⟩
  X'[i] ≃ X[i] := by
-- proof
  aesop


-- created on 2025-07-04
-- updated on 2026-11-20
