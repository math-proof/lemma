import Lemma.Bool.HEq.Iff
open Bool Nat


@[path]
private lemma homogeneous
  {p : Prop}
-- given
  (h_a h_b : p) :
-- imply
  h_a ≍ h_b := by
-- proof
  simp

@[path]
private lemma main
  {p q : Prop}
-- given
  (h_p : p)
  (h_q : q) :
-- imply
  h_p ≍ h_q := by
-- proof
  apply HEq.Iff.heq_of_proofs_of_iff
  constructor <;>
  ·
    intro h
    assumption


-- created on 2025-07-13
-- updated on 2026-12-14
