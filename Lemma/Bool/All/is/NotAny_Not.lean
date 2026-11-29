import Lemma.Bool.Any.is.NotAll_Not
open Bool


/--
attribute generated:
- [path](?lemma=Bool.All.is.NotAny_Not)
- [comm](?lemma=Bool.All.is.NotAny_Not)
- [mpr](?lemma=Bool.All.is.NotAny_Not)
-/
@[path, comm, mpr]
private lemma main
-- given
  (p : α → Prop) :
-- imply
  (∀ x : α, p x) ↔ ¬∃ x : α, ¬p x := by
-- proof
  rw [Any.is.NotAll_Not]
  simp


-- created on 2024-07-01
