import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Insert.is.Eq.ou.In)
- [comm](?lemma=Set.In_Insert.is.Eq.ou.In)
- [mp](?lemma=Set.In_Insert.is.Eq.ou.In)
- [mpr](?lemma=Set.In_Insert.is.Eq.ou.In)
-/
@[path, comm, mp, mpr]
private lemma main
  {a e : α}
  {s : Set α} :
-- imply
  e ∈ insert a s ↔ e = a ∨ e ∈ s :=
-- proof
  Set.mem_insert_iff


-- created on 2026-08-06
