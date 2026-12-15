import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p : α → Prop}
  {A : Set α}

-- given
  (h : ∀ x ∈ A, p x)
  (x : α):
-- imply
  p x ∨ x ∉ A :=
-- proof
  (Classical.em (x ∈ A)).elim
    (fun hx => Or.inl (h x hx))
    (fun hx => Or.inr hx)


-- created on 2018-12-02
-- updated on 2026-12-15
