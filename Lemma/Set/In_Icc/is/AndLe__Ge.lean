import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Icc.is.AndLe__Ge)
- [comm](?lemma=Set.In_Icc.is.AndLe__Ge)
- [mp](?lemma=Set.In_Icc.is.AndLe__Ge)
- [mpr](?lemma=Set.In_Icc.is.AndLe__Ge)
-/
@[path, comm, mp, mpr]
private lemma main
  {a b x : ℝ} :
-- imply
  x ∈ Set.Icc a b ↔ a ≤ x ∧ x ≤ b :=
-- proof
  Set.mem_Icc


-- created on 2021-03-26
-- updated on 2026-10-26
