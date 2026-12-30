module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.GroupTheory.QuotientGroup.Basic
open QuotientGroup
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[quotientEquivRangeQuotient_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/QuotientGroup/Basic.lean)
-/
@[path]
private lemma main
  [CommGroup A] [CommGroup C]
  {f : A →* C}
  {B : Subgroup A}
  {a : A}
-- given
  (hB : f.ker ≤ B) :
-- imply
  quotientEquivRangeQuotient f B hB (QuotientGroup.mk a) =
      QuotientGroup.mk (f.rangeRestrict a) := by
-- proof
  apply QuotientGroup.quotientEquivRangeQuotient_mk f B hB a


-- created on 2026-10-20
-- updated on 2026-12-30