import Lemma.Nat.Lt.is.All.Lt
open Nat


@[path]
private lemma main
  [Preorder α]
  {x y : Tensor α (n :: s)}
-- given
  (h : x < y) :
-- imply
  ∀ i : Fin n, x[i] < y[i] :=
-- proof
  Lt.is.All.Lt.mp h

@[path]
private lemma ndarray
  [Preorder α]
  {x y : NDArray α (n :: s)}
-- given
  (h : x < y) :
-- imply
  ∀ i : Fin n, x[i] < y[i] := by
-- proof
  intro i
  change ∀ j, x[i].data j < y[i].data j
  intro j
  exact h _


-- created on 2022-03-31
-- updated on 2026-11-29
