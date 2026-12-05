module
public import Initialize.Tactic.Attr.Basic
public import Theorem.GroupTheory.BurnsidePaqb.ClassSum.Part3
open BurnsidePaqb Classical


/--
[classSum_central](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/ClassSum.lean)
-/
@[path]
private lemma classSum_central_aux
  [Group G] [Fintype G]
  {g h : G} :
-- imply
  classSum (conjClass g) * MonoidAlgebra.of ℂ G h =
    MonoidAlgebra.of ℂ G h * classSum (conjClass g) := by
-- proof
  apply BurnsidePaqb.classSum_central g h

/--
[classSum_central'](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/ClassSum.lean)
-/
@[path]
private lemma classSum_central'_aux
  [Group G] [Fintype G]
  {g : G}
  {w : MonoidAlgebra ℂ G} :
-- imply
  w * classSum (conjClass g) = classSum (conjClass g) * w := by
-- proof
  apply BurnsidePaqb.classSum_central' g w

/--
[classRep_spec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/ClassSum.lean)
-/
@[path]
private lemma classRep_spec_aux
  [Group G] [Fintype G]
  {l : ConjClasses G} :
-- imply
  ConjClasses.mk (classRep l) = l := by
-- proof
  apply BurnsidePaqb.classRep_spec l

/--
[carrier_toFinset](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/ClassSum.lean)
-/
@[path]
private lemma carrier_toFinset_aux
  [Group G] [Fintype G]
  {l : ConjClasses G} :
-- imply
  (l.carrier).toFinset = conjClass (classRep l) := by
-- proof
  classical
  apply BurnsidePaqb.carrier_toFinset l

/--
[structConst_conj](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/ClassSum.lean)
-/
@[path]
private lemma structConst_conj_aux
  [Group G] [Fintype G]
  {gi gj u z : G}
-- given
  (h : IsConj u z) :
-- imply
  structConst (conjClass gi) (conjClass gj) u =
    structConst (conjClass gi) (conjClass gj) z := by
-- proof
  apply BurnsidePaqb.structConst_conj gi gj u z h

/--
[coeff_classSum_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/ClassSum.lean)
-/
@[path]
private lemma coeff_classSum_mul_aux
  [Group G] [Fintype G]
  {Ci Cj : Finset G}
  {u : G} :
-- imply
  (classSum Ci * classSum Cj).coeff u = (structConst Ci Cj u : ℂ) := by
-- proof
  apply BurnsidePaqb.coeff_classSum_mul Ci Cj u

/--
[classSum_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/ClassSum.lean)
-/
@[path]
private lemma classSum_mul_aux
  [Group G] [Fintype G]
  {gi gj : G} :
-- imply
  classSum (conjClass gi) * classSum (conjClass gj)
    = ∑ l : ConjClasses G, (structConst (conjClass gi) (conjClass gj) (classRep l) : ℂ)
    • classSum (l.carrier).toFinset := by
-- proof
  classical
  apply BurnsidePaqb.classSum_mul gi gj

/--
[classSum_carrier_central](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/BurnsidePaqb/ClassSum.lean)
-/
@[path]
private lemma main
  [Group G] [Fintype G]
  {l : ConjClasses G}
  {w : MonoidAlgebra ℂ G} :
-- imply
  w * classSum (l.carrier).toFinset
    = classSum (l.carrier).toFinset * w := by
-- proof
  classical
  apply BurnsidePaqb.classSum_carrier_central l w


-- created on 2026-10-24
-- updated on 2026-12-06
