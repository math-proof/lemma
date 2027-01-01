module
public import Instance.CoeSort.Set.Type
@[expose] public section


namespace Chapter3

abbrev SetTheory.Set.replace [SetTheory] (A:Set) {P: A → Object → Prop}
  (hP : ∀ x y y', P x y ∧ P x y' → y = y') : Set := SetTheory.replace A P hP

end Chapter3
