import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n m : ℕ}
  {x : Fin n → ℝ}
  {y : Fin m → ℝ}
  {a : ℝ}
-- given
  (h₀ : |a - (∑ i, x i) / n| ≤ |a - (∑ j, y j) / m|) :
-- imply
  (a - (∑ i, x i) / n) ^ 2 ≤ (a - (∑ j, y j) / m) ^ 2 := by
-- proof
  simpa [sq_abs] using (sq_le_sq.mpr h₀)


-- created on 2019-11-09
-- updated on 2026-12-30
-- of-removal: relocated from Finset/LeAddSDivS/of/… (canonical path is Vector).
-- Accepted style lint (path-preserving): fin-getelem-app is a false positive
-- (x, y are Pi functions `Fin _ → ℝ`, so `x[i]` does not typecheck);
-- prefer-unicode-pow left as `^ 2` because the `²` postfix is not in scope here.
