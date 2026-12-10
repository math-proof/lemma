module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Theorem.Analysis.Asymptotics.CatalanAsymptoticExpansion.Part6


public section

/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# Stirling-type asymptotic expansions of Catalan numbers

This file proves all-orders logarithmic asymptotic expansions of the Catalan
numbers by solving their first-difference equation with Bernoulli polynomials.
-/
namespace MetaMathlibExt

open scoped BigOperators

@[expose] noncomputable def catalanExpLogStep (α β : ℝ) (y : ℝ) : ℝ :=
  Real.log (1 + α * y) - Real.log (1 + β * y) +
    (β - α) * Real.log (1 + y)

@[expose] noncomputable def catalanExpLogRemainder (α β : ℝ) (M : ℕ) (y : ℝ) : ℝ :=
  (Real.log (1 + α * y) - catalanExpLogTaylor α (M + 1) y) -
    (Real.log (1 + β * y) - catalanExpLogTaylor β (M + 1) y) +
    (β - α) * (Real.log (1 + y) - catalanExpLogTaylor 1 (M + 1) y)

end MetaMathlibExt
