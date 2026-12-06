import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Inter.is.In.In)
- [comm](?lemma=Set.In.In.is.In_Inter)
- [mp](?lemma=Set.In.In.of.In_Inter)
- [mpr](?lemma=Set.In_Inter.of.In.In)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (e : α)
  (A B : Set α) :
-- imply
  e ∈ A ∩ B ↔ e ∈ A ∧ e ∈ B :=
-- proof
  Set.mem_inter_iff e A B


-- created on 2025-05-01
