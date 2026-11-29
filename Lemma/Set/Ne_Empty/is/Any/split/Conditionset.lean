import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.Ne_Empty.is.Any.split.Conditionset)
- [mp](?lemma=Set.Ne_Empty.is.Any.split.Conditionset)
- [mpr](?lemma=Set.Ne_Empty.is.Any.split.Conditionset)
-/
@[path, mp, mpr]
private lemma main
  {S : Set ℂ}
  {p : ℂ → Prop} :
-- imply
  {x | x ∈ S ∧ p x} ≠ ∅ ↔ ∃ x ∈ S, p x := by
-- proof
  constructor
  ·
    intro h
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
    exact ⟨x, hx.1, hx.2⟩
  ·
    intro ⟨x, hx, hp⟩
    exact Set.nonempty_iff_ne_empty.mp ⟨x, hx, hp⟩


-- created on 2026-10-07
