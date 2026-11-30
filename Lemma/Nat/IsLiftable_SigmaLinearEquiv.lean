module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.CoxeterGroup.CoxeterHomomorphism.Part2
open Finset BigOperators CoxeterGroup
public section


/--
[sigmaLinearEquiv_isLiftable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/CoxeterHomomorphism.lean)
-/
@[path]
private lemma main
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B} :
-- imply
  M.IsLiftable (fun s => sigmaLinearEquiv M s) := by
-- proof
  apply CoxeterGroup.sigmaLinearEquiv_isLiftable M

/--
[coxeterRepresentation_simple](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/CoxeterHomomorphism.lean)
-/
@[path]
private lemma coxeterRepresentation_simple_eq_aux
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}
  {s : B} :
-- imply
  coxeterRepresentation M cs (cs.simple s) = sigmaLinearEquiv M s := by
-- proof
  apply CoxeterGroup.coxeterRepresentation_simple M cs s

/--
[coxeterRepresentation_wordProd_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/CoxeterHomomorphism.lean)
-/
@[path]
private lemma coxeterRepresentation_wordProd_apply_eq_aux
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}
  {word : List B}
  {v : B → ℝ} :
-- imply
  (coxeterRepresentation M cs (cs.wordProd word)) v = wordSigma M word v := by
-- proof
  apply CoxeterGroup.coxeterRepresentation_wordProd_apply M cs word v


lemma sigmaLinearEquiv_isLiftable_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B} :
-- imply
  M.IsLiftable (fun s => sigmaLinearEquiv M s) :=
-- proof
  main


lemma coxeterRepresentation_simple_eq
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}
  {s : B} :
-- imply
  coxeterRepresentation M cs (cs.simple s) = sigmaLinearEquiv M s :=
-- proof
  coxeterRepresentation_simple_eq_aux


lemma coxeterRepresentation_wordProd_apply_eq
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}
  {word : List B}
  {v : B → ℝ} :
-- imply
  (coxeterRepresentation M cs (cs.wordProd word)) v = wordSigma M word v :=
-- proof
  coxeterRepresentation_wordProd_apply_eq_aux


-- created on 2026-10-24
