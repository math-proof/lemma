import Instance.Data.List.List
@[path]
private lemma main
  {s : List α}
-- given
  (h : IsConstant.is_constant s)
  (h₀ : α) :
-- imply
  ∀ x ∈ s, x = s.headD h₀ := by
-- proof
  match s with
  | .nil =>
    simp
  | .cons x xs =>
    simp [IsConstant.is_constant] at *
    intro x x_in_s
    exact h x x_in_s


-- created on 2024-07-01
-- updated on 2026-12-30
