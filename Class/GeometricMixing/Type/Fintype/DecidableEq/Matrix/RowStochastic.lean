module
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Instance.Probability.Process.StochasticProcessTypes
public import Class.DoeblinMinorization.Type.Fintype.Matrix.RowStochastic
public import Class.Stationary.Type.Fintype.Function_Real.Matrix
@[expose] public section
open Finset Matrix WithLp Set
open scoped Matrix BigOperators


universe u
class GeometricMixing {S : Type u} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) [RowStochastic P] : Prop where
  mixing : ∃ (C ρ : ℝ) (μ : S → ℝ),
    0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ StochasticVec μ ∧ Stationary μ P ∧
    ∀ (x : S → ℝ) [StochasticVec x] (n : ℕ),
      (∑ s, |(x ᵥ* (P ^ n) - μ) s|) ≤ C * ρ ^ n
