import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Range.is.Any_Eq)
- [comm](?lemma=Set.In_Range.is.Any_Eq)
- [mp](?lemma=Set.In_Range.is.Any_Eq)
- [mpr](?lemma=Set.In_Range.is.Any_Eq)
-/
@[path, comm, mp, mpr]
private lemma main
  {ι : Sort u} {α : Type v} {f : ι → α} {a : α} :
-- imply
  a ∈ Set.range f ↔ ∃ x, f x = a :=
-- proof
  Iff.rfl


-- created on 2026-09-10
