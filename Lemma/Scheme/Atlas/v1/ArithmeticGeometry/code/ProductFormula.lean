module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open NumberField


/--
[product_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/ProductFormula.lean)
-/
@[path]
private lemma main
  [Field K]
  [NumberField K]
  {x : K}
-- given
  (h_x : x ≠ 0) :
-- imply
  (∏ w : InfinitePlace K, w x ^ w.mult) * ∏ᶠ w : FinitePlace K, w x = 1 :=
-- proof
  prod_abs_eq_one h_x

/--
[product_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/ProductFormula.lean)
-/
public abbrev NumberField.product_formula := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
