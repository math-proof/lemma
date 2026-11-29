import Lemma.Tensor.GetCast.as.Get.of.Eq.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetCast.as.Get.of.GtGet_0.Eq.GtLength_0)
- [fin](?lemma=Tensor.GetCast.as.Get.of.GtGet_0.Eq.GtLength_0)
- [cast](?lemma=Tensor.GetCast.as.Get.of.GtGet_0.Eq.GtLength_0)
- [cast.fin](?lemma=Tensor.GetCast.as.Get.of.GtGet_0.Eq.GtLength_0)
-/
@[path, fin, cast, cast.fin]
private lemma main
  {s s' : List ℕ}
-- given
  (h₀ : s.length > 0)
  (h₁ : s = s')
  (h_i : i < s[0])
  (X : Tensor α s) :
-- imply
  have h := congrArg (Tensor α) h₁
  have := GtLength.of.GtLength_0 h₀ X ⟨i, h_i⟩
  have := GtLength.of.GtLength_0 (h₁ ▸ h₀) (cast h X) ⟨i, by grind⟩
  (cast h X)[i] ≃ X[i] := by
-- proof
  aesop


-- created on 2025-07-04
-- updated on 2026-11-23
