/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/
/-
Copyright (c) 2024 AlgebraicCombinatorics contributors. All rights reserved.
Authors: AlgebraicCombinatorics contributors
-/

module
public import Mathlib
public import Lemma.PowerSeries.InfiniteProducts2
public import Lemma.Nat.NPartition
public import Theorem.RingTheory.LaurentSeries.Part2
@[expose] public section
open scoped LaurentPolynomial


namespace AlgebraicCombinatorics

/-- A balanced ternary representation of an integer `n` is an essentially finite
sequence `(b_i)_{i ∈ ℕ}` of elements in `{-1, 0, 1}` such that `n = ∑ b_i * 3^i`.

This corresponds to the Definition of balanced ternary representation in `sec.gf.laure`.
-/
structure BalancedTernaryRepresentation (n : ℤ) where
  /-- The sequence of digits -/
  digits : ℕ → BalancedTernaryDigit
  /-- Only finitely many digits are nonzero -/
  finite_support : {i | digits i ≠ 0}.Finite
  /-- The sum equals n -/
  sum_eq : ∑ᶠ i, (digits i).toInt * (3 : ℤ)^i = n

end AlgebraicCombinatorics
