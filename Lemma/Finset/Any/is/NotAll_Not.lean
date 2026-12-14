import Lemma.Bool.Any_Not.NotAll
open Bool Nat


/--
attribute generated:
- [path](?lemma=Finset.Any.is.NotAll_Not)
- [comm](?lemma=Finset.NotAll_Not.is.Any)
- [mp](?lemma=Finset.NotAll_Not.of.Any)
- [mpr](?lemma=Finset.Any.of.NotAll_Not)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (s : Finset ι)
  (p : ι → Prop) :
-- imply
  (∃ x : s, p x) ↔ ¬∀ x : s, ¬p x := by
-- proof
  constructor <;> 
    intro h
  ·
    intro h_All
    let ⟨x, h⟩ := h
    have h := h_All x
    contradiction
  ·
    have h := Any_Not.NotAll h
    simp at h
    let ⟨a, ha, pa⟩ := h
    use ⟨a, ha⟩


-- created on 2025-12-30
-- updated on 2026-12-14
