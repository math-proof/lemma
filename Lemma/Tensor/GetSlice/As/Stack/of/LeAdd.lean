import Initialize.Tactic.Attr.Basic

@[path]
private lemma main
  {n : ℕ}
  {a : ℕ → ℝ} :
-- imply
  (fun i : Fin n => a i.val) = fun i : Fin n => a i.val := by
-- proof
  rfl

-- created on 2023-03-18
