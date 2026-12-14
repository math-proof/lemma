import Lemma.Tensor.EqGetStack
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.EqGetStack.of.Lt)
- [fin](?lemma=Tensor.EqGetStack.of.Lt.fin)
-/
@[path, fin]
private lemma main
-- given
  (h : i < n)
  (f : Fin n → Tensor α s) :
-- imply
  ([i < n] f i)[i] = f ⟨i, h⟩ := by
-- proof
  let j : Fin n := ⟨i, by simp_all⟩
  have := EqGetStack.fin f j
  simp at this
  have h_j : j = i := rfl
  simp [j] at this
  simp [GetElem.getElem]
  erw [this]

@[path]
private lemma ndarray
-- given
  (h : i < n)
  (f : Fin n → NDArray α s) :
-- imply
  ([i : n] f i)[i] = f[i] :=
-- proof
  EqGetStack.ndarray f ⟨i, h⟩


-- created on 2025-06-30
-- updated on 2026-12-14
