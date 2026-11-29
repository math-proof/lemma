import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_SetOf.is.In.UFn)
- [comm](?lemma=Set.In_SetOf.is.In.UFn)
- [mp](?lemma=Set.In_SetOf.is.In.UFn)
- [mpr](?lemma=Set.In_SetOf.is.In.UFn)
-/
@[path, comm, mp, mpr]
private lemma main
  {x : α}
  {s : Set α}
  {f : α → Prop} :
-- imply
  x ∈ {a ∈ s | f a} ↔ x ∈ s ∧ f x :=
-- proof
  Iff.rfl


-- created on 2018-11-19
-- updated on 2026-10-26
