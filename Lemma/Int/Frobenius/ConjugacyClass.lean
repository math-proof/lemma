module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.RingTheory.Frobenius.ConjugacyClass
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[arithFrobConjClass_mem_carrier](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Frobenius/ConjugacyClass.lean)
-/
@[path]
private lemma main
  [CommRing R] [CommRing S] [Algebra R S] [Group G] [MulSemiringAction G S] [SMulCommClass G R S] [Finite G] [Algebra.IsInvariant R S G]
  {Q : Ideal S} [Q.IsPrime] [Finite (S ⧸ Q)] [Algebra.IsUnramifiedAt R Q] :
-- imply
  arithFrobAt R G Q ∈ (arithFrobConjClass (R := R) (G := G) Q).carrier := by
-- proof
  exact ConjClasses.mem_carrier_mk


/--
[arithFrobConjClass_mem_carrier](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Frobenius/ConjugacyClass.lean)
-/
public abbrev arithFrobConjClass_mem_carrier := @_root_.main

/--
[arithFrobConjClass_eq_of_under_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Frobenius/ConjugacyClass.lean)
-/
@[path]
private lemma arithFrobConjClass_eq_of_under_eq_path
  [CommRing R] [CommRing S] [Algebra R S] [Group G] [MulSemiringAction G S] [SMulCommClass G R S] [Finite G] [Algebra.IsInvariant R S G]
  {Q Q' : Ideal S} [Q.IsPrime] [Finite (S ⧸ Q)] [Algebra.IsUnramifiedAt R Q] [Q'.IsPrime] [Finite (S ⧸ Q')] [Algebra.IsUnramifiedAt R Q']
-- given
  (h : Q.under R = Q'.under R) :
-- imply
  arithFrobConjClass (R := R) (G := G) Q =
    arithFrobConjClass (R := R) (G := G) Q' := by
-- proof
  unfold arithFrobConjClass
  rw [ConjClasses.mk_eq_mk_iff_isConj]
  exact isConj_arithFrobAt R G Q Q' h


-- created on 2026-10-20
-- updated on 2026-12-30