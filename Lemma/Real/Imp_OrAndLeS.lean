import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {x y z : ℝ} :
-- imply
  x ≤ y → (x ≤ y ∧ z ≤ x) ∨ x < z := by
-- proof
  intro hxy
  if h : z ≤ x then
    exact Or.inl ⟨hxy, h⟩
  else
    exact Or.inr (by linarith)


-- created on 2019-11-18
