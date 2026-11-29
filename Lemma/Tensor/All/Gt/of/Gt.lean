import Lemma.Nat.Gt.is.All.Gt
open Nat


@[path]
private lemma main
  [Preorder α]
  {x y : Tensor α (n :: s)}
-- given
  (h : x > y) :
-- imply
  ∀ i : Fin n, x[i] > y[i] :=
-- proof
  Gt.is.All.Gt.mp h

@[path]
private lemma ndarray
  [Preorder α]
  {x y : NDArray α (n :: s)}
-- given
  (h : x > y) :
-- imply
  ∀ i : Fin n, x[i] > y[i] := by
-- proof
  intro i
  change ∀ j, y[i].data j < x[i].data j
  intro j
  exact h _


-- created on 2022-03-31
-- updated on 2026-11-29
