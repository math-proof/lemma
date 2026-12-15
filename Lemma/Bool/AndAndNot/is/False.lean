import Lemma.Bool.AndAnd__Not.is.False
import Lemma.Bool.Iff_Not.Iff_Not
import Lemma.Bool.Imp.Cond
open Bool


@[path]
private lemma main :
-- imply
  (¬p ∧ q) ∧ p ↔ False := by
-- proof
  let p' := ¬p
  have h := Iff_Not.Iff_Not (by rfl : p' ↔ ¬p)
  rw [h]
  simp
  apply Imp.Cond


-- created on 2024-07-01
-- updated on 2026-12-15
