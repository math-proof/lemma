/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/RingTheory/ClassGroup/CoprimeRepresentative.lean -/
module

public import Lemma.Int.ClassGroup.CoprimeRepresentative
open Ideal Int

public section

variable {A : Type*} [CommRing A] [IsDedekindDomain A]


example (c : ClassGroup A) (a : Ideal A) (ha : a ≠ ⊥) :
  ∃ (I : Ideal A) (hI : I ≠ ⊥),
    ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩ = c ∧
      IsCoprime I a := by
  exact ClassGroup.CoprimeRepresentative.exists_mk0_eq_and_isCoprime c (a := a) ha

example (I a : Ideal A) (hI : I ≠ ⊥) (ha : a ≠ ⊥) :
  ∃ J : Ideal A, IsCoprime J a ∧ Submodule.IsPrincipal (I * J) := by
  exact ClassGroup.CoprimeRepresentative (I := I) (a := a) hI ha

example (a : Ideal A) (ha : a ≠ ⊥) :
  ∃ J : Ideal A, IsCoprime J a ∧ Submodule.IsPrincipal ((⊤ : Ideal A) * J) := by
  exact ClassGroup.CoprimeRepresentative (I := ⊤) (a := a) top_ne_bot ha

