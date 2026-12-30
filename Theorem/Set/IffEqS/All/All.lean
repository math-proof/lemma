module
public import Abbrev.Analysis.Section_3_5.Part4
open Chapter3


@[simp]
public theorem Chapter3.SetTheory.Set.tuple_inj [SetTheory] {I : Chapter3.Set} {X : I → Chapter3.Set} (x y : ∀ i, X i) :
  tuple x = tuple y ↔ x = y := by
  simp only [tuple, coe_of_fun_inj, funext_iff, Subtype.mk.injEq, Subtype.val_inj]
