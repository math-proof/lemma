module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  {m : ℕ}
-- given
  (r : Fin m → ℕ) (i : RothMvIndex m) :
-- imply
  0 ≤ rothMvWeight r i := by
-- proof
  unfold rothMvWeight
  positivity


-- created on 2026-10-21
-- updated on 2026-11-29
