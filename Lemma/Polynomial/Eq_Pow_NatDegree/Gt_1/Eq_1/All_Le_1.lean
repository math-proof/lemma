import Initialize.Tactic.Attr.Basic


/--
[Valuation_map_eval_eq_pow_of_one_lt](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Valuation_map_eval_eq_pow_of_one_lt.lean)
-/
@[path]
private lemma main
  [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation R Γ₀}
  {f : Polynomial R}
  {x : R}
-- given
  (h₀ : ∀ i, v (f.coeff i) ≤ 1)
  (h₁ : v f.leadingCoeff = 1)
  (h₂ : v x > 1) :
-- imply
  v (f.eval x) = v x ^ f.natDegree := by
-- proof
  have hx0 : v x ≠ 0 := (zero_lt_one.trans h₂).ne'
  have hl' : v (f.coeff f.natDegree) = 1 := h₁
  have htop : v (f.coeff f.natDegree * x ^ f.natDegree) = v x ^ f.natDegree := by
    rw [map_mul, map_pow, hl', one_mul]
  have hlower : v ((Finset.range f.natDegree).sum (fun i => f.coeff i * x ^ i)) < v x ^ f.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ hx0) ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    calc
      _ ≤ 1 * v x ^ i := mul_le_mul' (h₀ i) le_rfl
      _ = v x ^ i := one_mul _
      _ < v x ^ f.natDegree := pow_lt_pow_right₀ h₂ hi
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
    Valuation.map_add_eq_of_lt_right _ (htop ▸ hlower), htop]


-- created on 2026-10-05
-- updated on 2026-12-31
