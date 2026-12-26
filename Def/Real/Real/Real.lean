module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-- The [exponential linear unit](https://docs.pytorch.org/docs/stable/generated/torch.nn.ELU.html)
with negative-branch scale `α` (default `1`). -/
noncomputable def Real.elu (x : ℝ) (α : ℝ := 1) : ℝ :=
  if x < 0 then α * (x.exp - 1) else x
