import Mathlib
import Initialize.Tactic.Attr.Basic


/--
[uniqueFactorizationMonoid_iff_isPrincipalIdealRing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DedekindUFDPID.lean)
-/
@[path]
private lemma uniqueFactorizationMonoid_iff_isPrincipalIdealRing
  {R : Type*}
  [CommRing R]
  [IsDedekindDomain R] :
-- imply
  UniqueFactorizationMonoid R ↔ IsPrincipalIdealRing R := by
-- proof
  constructor
  · intro
    exact IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid R
  · intro
    exact PrincipalIdealRing.to_uniqueFactorizationMonoid

/--
[isPrincipalIdealRing_iff_subsingleton_classGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DedekindUFDPID.lean)
-/
@[path]
private lemma isPrincipalIdealRing_iff_subsingleton_classGroup
  {R : Type*}
  [CommRing R]
  [IsDedekindDomain R] :
-- imply
  IsPrincipalIdealRing R ↔ Subsingleton (ClassGroup R) := by
-- proof
  constructor
  · intro
    have : Fintype.card (ClassGroup R) = 1 := card_classGroup_eq_one
    rw [← Fintype.card_le_one_iff_subsingleton]
    omega
  · intro
    let : Fintype (ClassGroup R) := Fintype.ofSubsingleton (default : ClassGroup R)
    rw [← card_classGroup_eq_one_iff]
    exact Fintype.card_ofSubsingleton _

/--
[uniqueFactorizationMonoid_iff_subsingleton_classGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DedekindUFDPID.lean)
-/
@[path]
private lemma uniqueFactorizationMonoid_iff_subsingleton_classGroup
  {R : Type*}
  [CommRing R]
  [IsDedekindDomain R] :
-- imply
  UniqueFactorizationMonoid R ↔ Subsingleton (ClassGroup R) :=
-- proof
  uniqueFactorizationMonoid_iff_isPrincipalIdealRing.trans
    isPrincipalIdealRing_iff_subsingleton_classGroup


-- created on 2026-10-23
-- updated on 2026-10-28
