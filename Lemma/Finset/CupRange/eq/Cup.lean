import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Finset.CupRange.eq.Cup)
- [comm](?lemma=Finset.Cup.eq.CupRange)
-/
@[path, comm]
private lemma main
-- given
  (n : ℕ)
  (f : ℕ → Set α) :
-- imply
  ⋃ k < n, f k = ⋃ k : Fin n, f k := by
-- proof
  ext x
  simp [Set.mem_iUnion]
  constructor
  ·
    rintro ⟨k, hk, hx⟩
    use ⟨k, hk⟩
  ·
    rintro ⟨k, hx⟩
    use k.val, k.isLt


-- created on 2020-07-24
-- updated on 2026-10-26
