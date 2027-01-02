module
public import Mathlib.Analysis.Normed.Lp.WithLp
@[expose] public section


noncomputable abbrev uniform_distribution.{u} {S : Type u} [Fintype S] : S → ℝ :=
  fun _ => 1 / Fintype.card S
