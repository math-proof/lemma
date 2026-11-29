import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.Subset.is.SDiff.eq.Empty)
- [comm](?lemma=Set.Subset.is.SDiff.eq.Empty)
- [mp](?lemma=Set.Subset.is.SDiff.eq.Empty)
- [mpr](?lemma=Set.Subset.is.SDiff.eq.Empty)
-/
@[path, comm, mp, mpr]
private lemma main
  {A B : Set α} :
-- imply
  A ⊆ B ↔ A \ B = ∅ := by
-- proof
  constructor
  ·
    grind
  ·
    intro h x hx
    by_contra hnot
    have : x ∈ A \ B := ⟨hx, hnot⟩
    rwa [h] at this


-- created on 2018-03-03
