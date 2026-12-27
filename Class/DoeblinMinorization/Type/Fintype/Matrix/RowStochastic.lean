module
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Instance.Probability.Process.StochasticProcessTypes
@[expose] public section
open Finset Matrix WithLp Set
open scoped Matrix BigOperators


universe u
class DoeblinMinorization {S : Type u} [Fintype S]
    (P : Matrix S S ℝ) [RowStochastic P] : Prop where
  minorize : ∃ (ε : ℝ) (ν : S → ℝ),
    0 < ε ∧ ε < 1 ∧ StochasticVec ν ∧ ∀ i j, P i j ≥ ε * ν j
