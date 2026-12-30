module
public import Abbrev.Analysis.Section_3_6
open Chapter3


@[refl]
public theorem Chapter3.SetTheory.Set.EqualCard.refl [SetTheory] (X : Chapter3.Set) :
  EqualCard X X :=
  ⟨id, _root_.Function.bijective_id⟩
