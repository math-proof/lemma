import Def.Tactic.Attr.NDArrayFin
import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Instance.Data.Tensor.Tensor
import Lemma.Tensor.GtLength.of.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetCast.as.Get.of.Eq.GtLength_0)
- [fin](?lemma=Tensor.GetCast.as.Get.of.Eq.GtLength_0.fin)
- [cast](?lemma=Tensor.GetCast.eq.Cast_Get.of.Eq.GtLength_0)
- [cast.fin](?lemma=Tensor.GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin)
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

@[path, cast]
private lemma ndarray
  {s s' : List ℕ}
-- given
  (h₀ : s.length > 0)
  (h₁ : s = s')
  (X : NDArray α s)
  (i : Fin s[0]) :
-- imply
  have h := congrArg (NDArray α) h₁
  have := GtLength.of.GtLength_0.ndarray h₀ X i
  have := GtLength.of.GtLength_0.ndarray (h₁ ▸ h₀) (cast h X) ⟨i, by grind⟩
  (cast h X)[i] ≃ X[i] := by
-- proof
  aesop

#ndarray_fin_providers ndarray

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

@[path, cast]
private lemma ndarray_right
  {s : List ℕ}
-- given
  (h₀ : s'.length > 0)
  (h₁ : s = s')
  (X : NDArray α s)
  (i : Fin s'[0]) :
-- imply
  have X' := cast (congrArg (NDArray α) h₁) X
  have := GtLength.of.GtLength_0.ndarray h₀ X' i
  have := GtLength.of.GtLength_0.ndarray (h₁ ▸ h₀) X ⟨i, by grind⟩
  X'[i] ≃ X[i] := by
-- proof
  aesop

#ndarray_fin_providers ndarray_right


-- created on 2025-07-04
-- updated on 2026-12-27
