module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[padic_isFractionRing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PadicField.lean)
-/
@[path]
private lemma main
  {p : ℕ} [Fact p.Prime] :
-- imply
  IsFractionRing ℤ_[p] ℚ_[p] :=
-- proof
  PadicInt.isFractionRing

/--
[padic_isFractionRing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PadicField.lean)
-/
public abbrev Definition_5_1.padic_isFractionRing := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
