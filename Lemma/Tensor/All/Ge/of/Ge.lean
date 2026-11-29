import Lemma.Nat.Ge.is.All.Ge
open Nat


@[path]
private lemma main
  [LE α]
  {x y : Tensor α (n :: s)}
-- given
  (h : x ≥ y) :
-- imply
  ∀ i : Fin n, x[i] ≥ y[i] :=
-- proof
  Ge.is.All.Ge.mp h

@[path]
private lemma ndarray
  [LE α]
  {x y : NDArray α (n :: s)}
-- given
  (h : x ≥ y) :
-- imply
  ∀ i : Fin n, x[i] ≥ y[i] := by
-- proof
  intro i
  change ∀ j, y[i].data j ≤ x[i].data j
  intro j
  exact h _


-- created on 2022-03-31
-- updated on 2026-11-29
