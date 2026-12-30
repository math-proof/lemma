module
public import Mathlib
@[expose] public section


namespace Nat.Partition

open ArithmeticFunction in
/-- The sum of divisors function σ(n) = ∑_{d|n} d.
    This is `ArithmeticFunction.sigma 1` in Mathlib. -/
abbrev divisorSum (n : ℕ) : ℕ := sigma 1 n

end Nat.Partition
