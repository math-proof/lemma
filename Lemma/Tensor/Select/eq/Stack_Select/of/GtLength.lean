import Lemma.Tensor.OfVectorMapToVector.eq.Stack
import Lemma.Tensor.Select.eq.OfVectorMapToVector.of.GtLength
open Tensor


@[path]
private lemma main
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : Tensor α (n :: s))
  (i : Fin s[d]) :
-- imply
  X.select ⟨d + 1, by grind⟩ ⟨i, by grind⟩ = [k < n] (X[k].select ⟨d, by grind⟩ i) := by
-- proof
  rw [Select.eq.OfVectorMapToVector.of.GtLength h]
  apply OfVectorMapToVector.eq.Stack (g := fun s => s.eraseIdx d)

@[path]
private lemma ndarray
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : NDArray α (n :: s))
  (i : Fin s[d]) :
-- imply
  X.select ⟨d + 1, by grind⟩ ⟨i, by grind⟩ = [k : n] (X[k].select ⟨d, by grind⟩ i) := by
-- proof
  rw [Select.eq.OfVectorMapToVector.of.GtLength.ndarray h]
  apply OfVectorMapToVector.eq.Stack.ndarray (g := fun s => s.eraseIdx d) (fun Y => Y.select ⟨d, h⟩ ⟨i, by grind⟩)


-- created on 2025-11-15
-- updated on 2026-12-20
