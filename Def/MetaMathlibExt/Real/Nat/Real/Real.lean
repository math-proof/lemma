module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
@[expose] public section


noncomputable def MetaMathlibExt.Pprod (C c : ℝ) (β : ℕ) : ℝ :=
  ∏ j ∈ Finset.range β, ((C - ((j : ℝ) + 1)) / (c - ((j : ℝ) + 1)))
