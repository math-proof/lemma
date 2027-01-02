module

public import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Theorem.Analysis.MeasureTheory.Section_1_1_2.Part2
public import Abbrev.Prop.SetEuclideanSpace'.SetEuclideanSpace'
public import Abbrev.SetEuclideanSpace'2
public section

open BoundedInterval

/-!
# Introduction to Measure Theory, Section 1.1.3: Connections with the Riemann integral

A companion to Section 1.1.3 of the book "An introduction to Measure Theory".

-/


/-- Definition 1.1.5.  (Riemann integrability) The interval {lean}`I` should be closed, though we will not enforce this.  We also permit the length to be 0. We index the tags and deltas starting from 0 rather than 1
in the text as this is slightly more convenient in Lean. -/
@[ext]
structure TaggedPartition (I: BoundedInterval) (n:ℕ) where
  x : Fin (n+1) → ℝ
  x_tag : Fin n → ℝ
  x_start : x 0 = I.a
  x_end : x (Fin.last n) = I.b
  x_mono : StrictMono x
  x_tag_between (i: Fin n) : x i.castSucc ≤ x_tag i ∧ x_tag i ≤ x i.succ

