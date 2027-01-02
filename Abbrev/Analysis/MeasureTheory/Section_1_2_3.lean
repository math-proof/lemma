module
public import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part15
public import Def.Analysis.MeasureTheory.Section_1_2_2
public import Abbrev.Prop.SetEuclideanSpace'
public import Def.Analysis.MeasureTheory.Section_1_2_3
open scoped Pointwise


public section

/-!
# Introduction to Measure Theory, Section 1.2.3: Non-measurable sets

A companion to (the introduction to) Section 1.2.3 of the book "An introduction to Measure Theory".

-/
/-- The quotient group ℝ/ℚ (reals modulo rationals) -/
abbrev RealModRat := ℝ ⧸ Rat.addSubgroup

