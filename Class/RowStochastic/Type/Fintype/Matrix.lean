module
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Abbrev.Probability.Process.StochasticProcessTypes.Part2
@[expose] public section
open Finset Matrix WithLp Set
open scoped Matrix BigOperators


universe u
class RowStochastic {S : Type u} [Fintype S] (P : Matrix S S ℝ) : Prop where
  stochastic : ∀ s, StochasticVec (P s)
