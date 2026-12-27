module
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Instance.Probability.Process.StochasticProcessTypes
public import Class.DoeblinMinorization.Type.Fintype.Matrix.RowStochastic
@[expose] public section
open Finset Matrix WithLp Set
open scoped Matrix BigOperators


universe u
class Stationary {S : Type u} [Fintype S] (μ : S → ℝ) (P : Matrix S S ℝ) : Prop where
  stationary : μ ᵥ* P = μ
