module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.QPochhammer
open MetaMathlibExt.QPochhammer
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[QPochhammer](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/QPochhammer.lean)
-/
@[path]
private lemma main
-- given
  (q : ℂ)
  (hq : ‖q‖ < 1) :
-- imply
  MetaMathlibExt.QPochhammer.qPochhammerInf 0 q hq = 1 :=
-- proof
  qPochhammerInf_zero_left q hq


/--
[QPochhammer](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/QPochhammer.lean)
-/
public abbrev qPochhammerInf_zero_left_eq := @_root_.main


/--
[QPochhammer](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/QPochhammer.lean)
-/
@[path]
private lemma hasProd_qPochhammerInf_eq_path
-- given
  (a q : ℂ)
  (hq : ‖q‖ < 1) :
-- imply
  HasProd (fun n : ℕ => (1 - a * q ^ n))
    (MetaMathlibExt.QPochhammer.qPochhammerInf a q hq) :=
-- proof
  hasProd_qPochhammerInf a q hq


/--
[QPochhammer](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/QPochhammer.lean)
-/
public abbrev hasProd_qPochhammerInf_eq := @_root_.hasProd_qPochhammerInf_eq_path


/--
[QPochhammer](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/QPochhammer.lean)
-/
@[path]
private lemma qPochhammerInf_one_zero_eq_path :
-- imply
  qPochhammerInf 1 0 (by simp) = 0 :=
-- proof
  qPochhammerInf_one_zero


/--
[QPochhammer](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/QPochhammer.lean)
-/
public abbrev qPochhammerInf_one_zero_eq := @_root_.qPochhammerInf_one_zero_eq_path


/--
[QPochhammer](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/QPochhammer.lean)
-/
@[path]
private lemma qPochhammerInfRaw_two_one_eq_path :
-- imply
  qPochhammerInfRaw 2 1 = 1 :=
-- proof
  qPochhammerInfRaw_two_one


-- created on 2026-10-11
-- updated on 2026-12-30