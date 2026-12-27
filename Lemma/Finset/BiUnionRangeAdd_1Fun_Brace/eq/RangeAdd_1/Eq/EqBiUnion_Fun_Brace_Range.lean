import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {p : ℕ → ℕ}
-- given
  (h₀ : (Finset.range n).biUnion (fun k => {p k}) = Finset.range n)
  (h₁ : p n = n) :
-- imply
  (Finset.range (n + 1)).biUnion (fun k => {p k}) = Finset.range (n + 1) := by
-- proof
  rw [Finset.range_add_one, Finset.biUnion_insert, h₀, h₁, Finset.insert_eq]


-- created on 2026-12-27
