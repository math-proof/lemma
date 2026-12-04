module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {a b : List α}
-- given
  (h₀ : a.length ≤ i)
  (h₁ : i < (a ++ b).length) :
-- imply
  (a ++ b)[i] = b[i - a.length]'(Nat.sub_lt_left_of_lt_add h₀ (by rwa [List.length_append] at h₁)) := by
-- proof
  simp_all


-- created on 2025-05-15
-- updated on 2026-12-04
