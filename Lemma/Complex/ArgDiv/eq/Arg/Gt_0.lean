import Lemma.Complex.ArgMul.eq.Arg.Gt_0
open Complex


@[path]
private lemma main
  {z : ℂ}
  {r : ℝ}
-- given
  (h : r > 0) :
-- imply
  arg (z / ↑r) = arg z := by
-- proof
  rw [div_eq_mul_inv, ← ofReal_inv, mul_comm]
  exact ArgMul.eq.Arg.Gt_0 (inv_pos.mpr h)


-- created on 2026-08-31
-- updated on 2026-12-16
