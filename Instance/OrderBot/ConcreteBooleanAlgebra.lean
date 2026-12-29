module
public import Instance.Analysis.MeasureTheory.Section_1_4_1
@[expose] public section


/-- Example 1.4.3 (the smallest algebra) -/
instance ConcreteBooleanAlgebra.instOrderBot {X:Type*} : OrderBot (ConcreteBooleanAlgebra X) :=
  {
    bot := {
      measurable := fun E => E = ∅ ∨ E = Set.univ
      empty_mem := by grind
      compl_mem := fun E hE => by grind
      union_mem := fun E F hE hF => by grind
    }
    bot_le := fun B E hE => by
      rcases hE with h | h
      · simpa [h] using B.empty_mem
      · simpa [h, Set.compl_empty] using B.compl_mem ∅ B.empty_mem
  }
