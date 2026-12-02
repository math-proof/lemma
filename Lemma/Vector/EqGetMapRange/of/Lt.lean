import Lemma.Vector.EqGetMapRange
open Vector


@[path]
private lemma main
-- given
  (h : i < n)
  (f : Fin n → α) :
-- imply
  ((List.Vector.range n).map f)[i] = f ⟨i, h⟩ := by
-- proof
  rw [GetElem.getElem]
  apply EqGetMapRange.fin

@[path]
private lemma Fun
-- given
  (h : i < n)
  (f : Fin n → α) :
-- imply
  ((Function.range n).map f)[i] = f ⟨i, h⟩ := by
-- proof
  rw [GetElem.getElem]
  exact EqGetMapRange.fun (i := (⟨i, h⟩ : Fin n))


-- created on 2025-06-29
-- updated on 2026-12-02
