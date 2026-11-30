module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.CoxeterGroup.Basic.Part3
open CoxeterGroup
public section


/--
[formVal_symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/Basic.lean)
-/
@[path]
private lemma main
  {M : CoxeterMatrix B}
  {s t : B} :
-- imply
  formVal M s t = formVal M t s := by
-- proof
  apply CoxeterGroup.formVal_symm M s t

/--
[formVal_diag](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/Basic.lean)
-/
@[path]
private lemma formVal_diag_eq_aux
  {M : CoxeterMatrix B}
  {s : B} :
-- imply
  formVal M s s = 1 := by
-- proof
  apply CoxeterGroup.formVal_diag M s

/--
[bilinForm_e_e](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/Basic.lean)
-/
@[path]
private lemma bilinForm_e_e_eq_aux
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s t : B} :
-- imply
  bilinForm M (e s) (e t) = formVal M s t := by
-- proof
  apply CoxeterGroup.bilinForm_e_e M s t

/--
[sigma_e_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/Basic.lean)
-/
@[path]
private lemma sigma_e_self_eq_aux
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s : B} :
-- imply
  sigma M s (e s) = fun t => -e s t := by
-- proof
  apply CoxeterGroup.sigma_e_self M s


lemma formVal_symm_eq
  {M : CoxeterMatrix B}
  {s t : B} :
-- imply
  formVal M s t = formVal M t s :=
-- proof
  main


lemma formVal_diag_eq
  {M : CoxeterMatrix B}
  {s : B} :
-- imply
  formVal M s s = 1 :=
-- proof
  formVal_diag_eq_aux


lemma bilinForm_e_e_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s t : B} :
-- imply
  bilinForm M (e s) (e t) = formVal M s t :=
-- proof
  bilinForm_e_e_eq_aux


lemma sigma_e_self_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s : B} :
-- imply
  sigma M s (e s) = fun t => -e s t :=
-- proof
  sigma_e_self_eq_aux


-- created on 2026-10-24
