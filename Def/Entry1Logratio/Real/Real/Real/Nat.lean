module
public import Def.Analysis.SpecialFunctions.Part1Ch9Entry1Logratio
@[expose] public section


namespace Ramanujan.Part1Ch9.Entry1Logratio

open Asymptotics Filter Finset Complex Topology MeasureTheory in
noncomputable def entry1_oddLimit (r : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ range ((r - 1) / 2 + 1),
    (-1 : ℝ) ^ k * chapter9Entry1Constant (r - 2 * k) a *
      x ^ (2 * k) / ((2 * k).factorial : ℝ)

open Asymptotics Filter Finset Complex Topology MeasureTheory in
noncomputable def entry1_evenLimit (r : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ range (r / 2),
    (-1 : ℝ) ^ k * chapter9Entry1Constant (r - 2 * k - 1) a *
      x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

end Ramanujan.Part1Ch9.Entry1Logratio
