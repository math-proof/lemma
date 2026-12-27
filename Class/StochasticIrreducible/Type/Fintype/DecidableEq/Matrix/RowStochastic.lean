module
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Abbrev.Probability.Process.StochasticProcessTypes.Part2
public import Class.RowStochastic.Type.Fintype.Matrix
@[expose] public section
open Finset Matrix WithLp Set
open scoped Matrix BigOperators


universe u
class StochasticIrreducible {S : Type u} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) [RowStochastic P] : Prop where
  irreducible : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j
