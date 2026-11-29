import Mathlib.Analysis.Calculus.Deriv.Mul
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Real.Mul.eq.Grad)
- [comm](?lemma=Real.Mul.eq.Grad)
-/
@[path, comm]
private lemma main
  {f : ℝ → ℝ}
  {x y : ℝ} :
-- imply
  deriv f x * y = deriv (fun x' => f x' * y) x :=
-- proof
  (deriv_mul_const_field y).symm


-- created on 2020-06-27
