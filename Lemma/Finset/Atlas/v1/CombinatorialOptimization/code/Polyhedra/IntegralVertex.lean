import Mathlib
import Initialize.Tactic.Attr.Basic


/--
[vertex_integral_of_det_pm_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Polyhedra/IntegralVertex.lean)
-/
@[path]
private lemma vertex_integral_of_det_pm_one
  {m n : ℕ}
  {A : Matrix (Fin m) (Fin n) ℤ}
  {b : Fin m → ℤ}
  {rows : Fin n → Fin m}
  {y : Fin n → ℝ}
-- given
  (hrows : Function.Injective rows)
  (hy_feasible : ∀ i, ∑ j, (A i j : ℝ) * y j ≤ (b i : ℝ))
  (hy_tight : ∀ k, ∑ j, (A (rows k) j : ℝ) * y j = (b (rows k) : ℝ))
  (hdet : (A.submatrix rows id).det = 1 ∨ (A.submatrix rows id).det = -1) :
-- imply
  ∀ j, ∃ z : ℤ, y j = (z : ℝ) := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
