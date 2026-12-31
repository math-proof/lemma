module
public import Theorem.Analysis.Section_3_5.Part5
@[expose] public section


namespace Chapter3

/-- Example 3.5.5. A function of two variables can be thought of as a function of a pair. -/
noncomputable abbrev SetTheory.Set.curry_equiv [SetTheory] {X Y Z:Set} : (X → Y → Z) ≃ (X ×ˢ Y → Z) := {
  toFun f z := f (fst z) (snd z)
  invFun f x y := f (mk_cartesian x y)
  left_inv _ := by ext; simp
  right_inv _ := by simp
}

end Chapter3
