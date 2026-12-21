import Lemma.Tensor.SEqStackS_UFnGet.of.Eq
import Lemma.Tensor.Select.eq.Stack_Select.of.GtLength
open Tensor


@[path]
private lemma main
  {d : ℕ}
-- given
  (h_n : n = m)
  (h_d : s.length > d)
  (X : Tensor α (n :: s))
  (i : Fin s[d]) :
-- imply
  have : X.length = m := by aesop
  X.select ⟨d + 1, by grind⟩ ⟨i, by grind⟩ ≃ [k < m] (X[k].select ⟨d, by simpa⟩ ⟨i, by simp⟩) := by
-- proof
  simp only [Select.eq.Stack_Select.of.GtLength h_d X i]
  apply SEqStackS_UFnGet.of.Eq (g := (·.eraseIdx d)) h_n (·.select ⟨d, by simpa⟩ ⟨i, by simp⟩)

@[path]
private lemma ndarray
  {d : ℕ}
-- given
  (h_n : n = m)
  (h_d : s.length > d)
  (X : NDArray α (n :: s))
  (i : Fin s[d]) :
-- imply
  have : X.length = m := by aesop
  X.select ⟨d + 1, by grind⟩ ⟨i, by grind⟩ ≃ [k : m] (X[k].select ⟨d, by simpa⟩ ⟨i, by simp⟩) := by
-- proof
  simp only [Select.eq.Stack_Select.of.GtLength.ndarray h_d X i]
  apply SEqStackS_UFnGet.of.Eq.ndarray (g := (·.eraseIdx d)) h_n (·.select ⟨d, by simpa⟩ ⟨i, by simp⟩)


-- created on 2025-11-15
-- updated on 2026-12-21
