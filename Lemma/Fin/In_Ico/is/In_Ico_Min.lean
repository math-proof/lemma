import Initialize.Tactic.Attr.Basic
import Theorem.Data.Set.Sets


/--
attribute generated:
- [path](?lemma=Fin.In_Ico.is.In_Ico_Min)
- [comm](?lemma=Fin.In_Ico.is.In_Ico_Min)
- [mp](?lemma=Fin.In_Ico.is.In_Ico_Min)
- [mpr](?lemma=Fin.In_Ico.is.In_Ico_Min)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (k : Fin n)
  (a b : ℕ) :
-- imply
  ↑k ∈ Ico a b ↔ ↑k ∈ Ico a (n ⊓ b) := by
-- proof
  grind


-- created on 2026-08-08
