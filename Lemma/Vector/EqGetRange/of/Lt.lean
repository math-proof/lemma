import Lemma.Vector.EqGetRange
open Vector


@[path]
private lemma main
  {n : ℕ}
-- given
  (h : i < n) :
-- imply
  (List.Vector.range n)[i] = i := by
-- proof
  let i' : Fin n := ⟨i, h⟩
  have : i' = i := rfl
  have := EqGetRange i'
  simp_all

@[path]
private lemma Fun
  {n : ℕ}
-- given
  (h : i < n) :
-- imply
  (Function.range n)[i] = i := by
-- proof
  rw [GetElem.fin_apply (Function.range n) i h]
  simp [Function.range]


-- created on 2025-06-03
-- updated on 2026-11-29
