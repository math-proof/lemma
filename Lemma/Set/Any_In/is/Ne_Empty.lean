import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.Any_In.is.Ne_Empty)
- [comm](?lemma=Set.Ne_Empty.is.Any_In)
- [mp](?lemma=Set.Ne_Empty.of.Any_In)
- [mpr](?lemma=Set.Any_In.of.Ne_Empty)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (S : Set α) :
-- imply
  (∃ e : α, e ∈ S) ↔ S ≠ ∅ := by
-- proof
  have := Set.nonempty_iff_ne_empty (s := S)
  simp [Set.Nonempty] at this
  assumption


-- created on 2025-07-19
-- updated on 2026-10-26
