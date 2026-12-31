module
public import Mathlib
public import Abbrev.Analysis.Section_3_1_api
public import Abbrev.Analysis.Section_3_2_api
public import Theorem.Analysis.Section_3_4.Part8
public import Abbrev.Set.SimeqProdS.Set
public import Abbrev.Set.SimeqFunctionS
public import Abbrev.Set.Set.Function_Set
open Chapter3


@[simp]
public theorem Chapter3.SetTheory.Set.tuple_inj [SetTheory] {I : Chapter3.Set} {X : I → Chapter3.Set} (x y : ∀ i, X i) :
  tuple x = tuple y ↔ x = y := by
  simp only [tuple, coe_of_fun_inj, funext_iff, Subtype.mk.injEq, Subtype.val_inj]
