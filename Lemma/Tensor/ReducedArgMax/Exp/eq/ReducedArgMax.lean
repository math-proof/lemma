import Def.FunctionFin.Fin
import Theorem.Algebra.BigOperators.Reduced
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [NeZero (n : ℕ)]
  {x : Fin n → ℝ} :
-- imply
  x.exp.finArgmax = x.finArgmax := by
-- proof
  simp only [Function.finArgmax, Function.exp_apply, Real.exp_le_exp]


-- created on 2021-12-20
-- updated on 2026-12-21
