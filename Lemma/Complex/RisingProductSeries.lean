module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Topology.Algebra.InfiniteSum.RisingProductSeries
open Complex
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[RisingProductSeries](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecificLimits/RisingProductSeries.lean)
-/
@[path]
private lemma main
-- given
  (b c : ℂ)
  (hc : ∀ r : ℕ, c + b * ((r + 1 : ℕ) : ℂ) ≠ 0)
  (x : ℂ) :
-- imply
  Summable (fun j : ℕ =>
    (-b) ^ j * x ^ (j + 1) / ∏ r < j + 1, (c + b * ((r + 1 : ℕ) : ℂ))) := by
-- proof
  simpa only [Nat.Iio_eq_range] using summable_neg_pow_mul_pow_div_prod_add_mul x hc


-- created on 2026-10-11
-- updated on 2026-12-30