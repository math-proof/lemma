import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q : Prop}
-- given
  (h : p ↔ q) :
-- imply
  p ≍ q := by
-- proof
  have := h
  simpa

@[path]
private lemma heq_of_proofs_of_iff
  {p q: Prop}
-- given
  (h_p : p)
  (h_q : q)
  (h : p ↔ q):
-- imply
  h_p ≍ h_q := by
-- proof
  have := h
  aesop


-- created on 2025-07-08
-- updated on 2026-12-14
