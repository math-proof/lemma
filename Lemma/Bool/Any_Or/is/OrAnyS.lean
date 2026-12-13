import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Any_Or.is.OrAnyS)
- [comm](?lemma=Bool.OrAnyS.is.Any_Or)
- [mp](?lemma=Bool.OrAnyS.of.Any_Or)
- [mpr](?lemma=Set.Any_Or.Or_Any.exists_mem_or_of_exists_or_exists)
-/
@[path, comm, mp, mpr]
private lemma main
  {p q : α → Prop} :
-- imply
  (∃ x : α, p x ∨ q x) ↔ (∃ x : α, p x) ∨ (∃ x : α, q x) := by
-- proof
  grind

@[path, comm, mp, mpr]
private lemma set
  {p q : α → Prop}
  {s : Set α}:
-- imply
  (∃ x ∈ s, p x ∨ q x) ↔ (∃ x ∈ s, p x) ∨ (∃ x ∈ s, q x) := by
-- proof
  aesop


-- created on 2019-02-28
-- updated on 2026-12-14
