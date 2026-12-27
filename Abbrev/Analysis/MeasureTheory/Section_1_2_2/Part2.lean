module
public import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part15
public import Theorem.Analysis.MeasureTheory.Section_1_2_2.Part2


@[expose] public section


open BoundedInterval


abbrev CantorInterval (n:ℕ) : Set ℝ := ⋃ a : Fin n → ({0, 2}:Set ℕ), (Icc (∑ i, (a i)/(3:ℝ)^(i.val+1)) (∑ i, a i/(3:ℝ)^(i.val+1) + 1/(3:ℝ)^n)).toSet

abbrev CantorSet : Set ℝ := ⋂ n : ℕ, CantorInterval n

