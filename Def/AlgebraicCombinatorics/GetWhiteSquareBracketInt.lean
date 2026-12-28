module
public import Mathlib
@[expose] public section
open scoped Nat PowerSeries
open scoped ArithmeticFunction.sigma


/-- The sum of divisors generating function: S = ∑_{k>0} σ(k) x^k.
This is the generating function for the sum of divisors function σ₁. -/
noncomputable def AlgebraicCombinatorics.sigmaSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (σ 1 n : ℤ)
