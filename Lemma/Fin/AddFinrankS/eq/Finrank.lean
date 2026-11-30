module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
open Module LinearMap
public section


@[path]
private lemma main
  [DivisionRing F]
  [AddCommGroup V]
  [Module F V]
  [FiniteDimensional F V]
  [AddCommGroup W]
  [Module F W]
  {T : V →ₗ[F] W} :
-- imply
  finrank F (ker T) + finrank F (range T) = finrank F V := by
-- proof
  have h := T.finrank_range_add_finrank_ker
  omega


-- created on 2026-10-23
-- updated on 2026-11-29
