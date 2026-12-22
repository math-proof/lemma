import Def.FunctionFin.Fin
import Theorem.Algebra.BigOperators.Reduced
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [NeZero (n : ℕ)]
  {x : Fin n → ℝ} :
-- imply
  x.exp.Argmax = x.Argmax := by
-- proof
  simp only [Function.Argmax, Function.exp_apply, Real.exp_le_exp]


-- created on 2021-12-20
-- updated on 2026-12-22
