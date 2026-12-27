module
public import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part15
public import Def.Analysis.MeasureTheory.Section_1_2_2


@[expose] public section


open BoundedInterval

open Pointwise


noncomputable abbrev IsCurve {d:ℕ} (C: Set (EuclideanSpace' d)) : Prop := ∃ (a b:ℝ) (γ: ℝ → EuclideanSpace' d), C = γ '' (Set.Icc a b) ∧ ContDiffOn ℝ 1 γ (Set.Icc a b)

