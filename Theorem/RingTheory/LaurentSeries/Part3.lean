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
public import Structure.AlgebraicCombinatorics.BalancedTernaryRepresentation.FunctionNatBalancedTernaryDigit.FiniteBraceCond_NeDigits_0.EqSum_MulToIntDigits_Pow3
open scoped LaurentPolynomial

/-!
# Laurent Power Series

This file formalizes the content from Section `sec.gf.laure` of the textbook,
covering Laurent power series and related concepts.

## Main Definitions

* `BinaryRepresentation` - A binary representation of a nonnegative integer
* `BalancedTernaryRepresentation` - A balanced ternary representation of an integer
* `DoublyInfinitePowerSeries` - The K-module K[[x^±]] of all families indexed by ℤ
* `DoublyInfinitePowerSeries.IsLaurentSeries` - Predicate for when a doubly infinite
  power series is a Laurent series (Definition `def.fps.laure.lauser`)
* We also use Mathlib's `LaurentPolynomial` for K[x^±] and `LaurentSeries` for K((x))

## Main Results

* `binaryRepresentation_unique` - Each n ∈ ℕ has a unique binary representation
* `balancedTernaryRepresentation_unique` - Each integer has a unique balanced ternary representation
* `isLaurentSeries_ofLaurentSeries` - Mathlib's LaurentSeries satisfies our IsLaurentSeries predicate
* `toLaurentSeries_ofLaurentSeries` / `ofLaurentSeries_toLaurentSeries` - Round-trip equivalence
  showing our definition matches Mathlib's
* `Int.isPWO_of_bddBelow` - Bounded below subsets of ℤ are partially well-ordered
* Properties of Laurent polynomials and Laurent series from Mathlib

## References

* [Grinberg, *Algebraic Combinatorics*], Section on Laurent power series
-/

public section


noncomputable section

namespace AlgebraicCombinatorics

/-! ### Helper definitions and lemmas for balanced ternary existence proof -/


/-- A digit is nonzero iff its toInt is nonzero -/
theorem BalancedTernaryDigit.ne_zero_iff_toInt_ne_zero (d : BalancedTernaryDigit) :
    d ≠ 0 ↔ d.toInt ≠ 0 := by
  cases d with
  | negOne => simp only [toInt, ne_eq]; decide
  | zero => simp only [toInt, ne_eq, not_true_eq_false, iff_false, not_not]; rfl
  | one => simp only [toInt, ne_eq]; decide

end AlgebraicCombinatorics
end
