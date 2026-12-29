module
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Order.BooleanAlgebra.Defs
public import Def.Analysis.MeasureTheory.Section_1_3_5.Part3
public import Def.Analysis.MeasureTheory.Section_1_4_1.Part3
public import Instance.SupSet.ConcreteBooleanAlgebra
public import Def.Analysis.MeasureTheory.Section_1_4_2.Part3


public section

/-- Exercise 1.4.12 -/
theorem ConcreteSigmaAlgebra.restrict_is_sigma {X:Type*} (B: ConcreteSigmaAlgebra X) (A:Set X): (B.restrict A).isSigmaAlgebra := by
  classical
  intro E hE
  choose E' hmeas heq using hE
  refine ⟨⋃ n, E' n, B.countable_union_mem E' hmeas, ?_⟩
  ext x
  simp [heq]

