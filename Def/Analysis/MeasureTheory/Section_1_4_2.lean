module
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Order.BooleanAlgebra.Defs
public import Def.Analysis.MeasureTheory.Section_1_3_5.Part3
public import Def.Analysis.MeasureTheory.Section_1_4_1.Part3
public import Instance.SupSet.ConcreteBooleanAlgebra
public import Class.Analysis.MeasureTheory.Section_1_4_2


@[expose] public section

def ConcreteBooleanAlgebra.isSigmaAlgebra {X: Type*} (B: ConcreteBooleanAlgebra X) : Prop :=
  ∀ E : ℕ → Set X, (∀ n, B.measurable (E n)) → B.measurable (⋃ n, E n)

