import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Finset.In_Inter.is.In.In)
- [comm](?lemma=Finset.In_Inter.is.In.In)
- [mp](?lemma=Finset.In_Inter.is.In.In)
- [mpr](?lemma=Finset.In_Inter.is.In.In)
-/
@[path, comm, mp, mpr]
private lemma main
  [DecidableEq ι]
-- given
  (e : ι)
  (A B : Finset ι) :
-- imply
  e ∈ A ∩ B ↔ e ∈ A ∧ e ∈ B :=
-- proof
  Finset.mem_inter


-- created on 2025-12-30
