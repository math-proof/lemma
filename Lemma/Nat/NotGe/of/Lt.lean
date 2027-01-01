import Lemma.Nat.Lt.is.Le.NotGe
open Nat


@[path]
private lemma main
  [Preorder α]
  {a b : α}
-- given
  (h : a < b) :
-- imply
  ¬a ≥ b := by
-- proof
  exact (Lt.is.Le.NotGe.mp h).2


-- created on 2025-03-21
-- updated on 2025-08-02
