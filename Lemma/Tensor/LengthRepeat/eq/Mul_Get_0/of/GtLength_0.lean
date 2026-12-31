import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
import Def.Tensor.Tensor_Set.Nat.FinLength
open Tensor


@[path]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  (X.repeat ⟨0, h⟩ n).length = n * s[0] := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0] <;>
    simp
  assumption

@[path]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  (X.repeat ⟨0, h⟩ n).length = n * s[0] := by
-- proof
  have h_set : (s.set 0 (n * s[0])).length > 0 := by simpa using h
  rw [Length.eq.Get_0.of.GtLength_0.ndarray h_set]
  simp


-- created on 2025-07-12
-- updated on 2026-12-10
