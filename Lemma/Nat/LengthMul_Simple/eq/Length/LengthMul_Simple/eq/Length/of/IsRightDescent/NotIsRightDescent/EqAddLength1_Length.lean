module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.Buildings.code.CoxeterGroup.StrongExchangeProof
open CoxeterBruhat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[exchange_length_analysis](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/StrongExchangeProof.lean)
-/
@[path]
private lemma main
  [Group W]
  {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}
  {v w : W}
  {i : B}
-- given
  (hcover : cs.length v + 1 = cs.length w)
  (hv_not_desc : ¬cs.IsRightDescent v i)
  (hw_desc : cs.IsRightDescent w i) :
-- imply
  cs.length (w * cs.simple i) = cs.length v ∧ cs.length (v * cs.simple i) = cs.length w := by
-- proof
  constructor
  · rcases cs.length_mul_simple w i with h | h
    · exfalso; exact not_lt.mpr (by omega) hw_desc
    · omega
  · rcases cs.length_mul_simple v i with h | h
    · omega
    · exfalso; exact hv_not_desc (by unfold CoxeterSystem.IsRightDescent; omega)


/--
[exchange_length_analysis](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/StrongExchangeProof.lean)
-/
public abbrev CoxeterBruhat.exchange_length_analysis := @_root_.main



/--
[strong_exchange_of_reflection_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/StrongExchangeProof.lean)
-/
@[path]
private lemma strong_exchange_of_reflection_id_path
  [Group W]
  {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}
-- given
  (hid : ReflectionIdentificationHyp cs) :
-- imply
  StrongExchangeForBruhat cs := by
-- proof
  intro v w t ht hvt hcover i hv_not_desc hw_desc
  have := hid.identify v w t ht hvt hcover i hv_not_desc hw_desc
  rwa [this] at hvt


-- created on 2026-10-24
-- updated on 2026-12-30