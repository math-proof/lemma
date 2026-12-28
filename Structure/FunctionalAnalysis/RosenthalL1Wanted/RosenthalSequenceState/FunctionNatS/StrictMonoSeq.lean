/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

module
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Nat.Nth
public import Theorem.Analysis.NormedSpace.RosenthalL1.Part19
@[expose] public section


namespace FunctionalAnalysis.RosenthalL1Wanted

structure RosenthalSequenceState where
  seq : ℕ → ℕ
  strict : StrictMono seq

end FunctionalAnalysis.RosenthalL1Wanted
