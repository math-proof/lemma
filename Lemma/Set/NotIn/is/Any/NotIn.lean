import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.NotIn.is.Any.NotIn)
- [mp](?lemma=Set.NotIn.is.Any.NotIn)
- [mpr](?lemma=Set.NotIn.is.Any.NotIn)
-/
@[path, mp, mpr]
private lemma main
  {n : ℕ}
  {x : Fin n → α}
  {S : Set α} :
-- imply
  (¬ ∀ i, x i ∈ S) ↔ ∃ i, x i ∉ S :=
-- proof
  not_forall


-- created on 2023-07-02
-- updated on 2026-10-26
