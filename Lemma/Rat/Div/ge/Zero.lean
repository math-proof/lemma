module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Rat.Div.ge.Zero.of.Ge_0.Ge_0
public import Lemma.Int.Ge_0
open Int Rat
public section


@[path]
private lemma main
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {a b : ℕ} :
-- imply
  (a : R) / (b : R) ≥ 0 := by
-- proof
  apply Div.ge.Zero.of.Ge_0.Ge_0 <;>
    apply Ge_0


-- created on 2025-07-06
-- updated on 2026-11-29
