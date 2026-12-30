module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.NumberTheoryI.code.PrimeSplitting
open Ideal Module
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[liesOver_of_dvd_map](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma main
  [CommRing A]
  [CommRing B]
  [IsDedekindDomain B]
  [Algebra A B]
  {p : Ideal A}
  {P : Ideal B}
  [hp : p.IsMaximal]
  [hP : P.IsPrime]
-- given
  (hdvd : P ∣ Ideal.map (algebraMap A B) p) :
-- imply
  P.LiesOver p := by
-- proof
  constructor
  have hle : Ideal.map (algebraMap A B) p ≤ P := Ideal.dvd_iff_le.mp hdvd
  have hle' : p ≤ P.under A := Ideal.map_le_iff_le_comap.mp hle
  have hne : P.under A ≠ ⊤ := Ideal.comap_ne_top (algebraMap A B) hP.ne_top
  exact hp.eq_of_le hne hle'


/--
[liesOver_of_dvd_map](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev liesOver_of_dvd_map := @_root_.main

/--
[dvd_map_of_liesOver](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma dvd_map_of_liesOver_path
  [CommRing A]
  [CommRing B]
  [IsDedekindDomain B]
  [Algebra A B]
  {p : Ideal A}
  {P : Ideal B}
  [hlo : P.LiesOver p] :
-- imply
  P ∣ Ideal.map (algebraMap A B) p := by
-- proof
  rwa [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]


/--
[dvd_map_of_liesOver](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev dvd_map_of_liesOver := @_root_.dvd_map_of_liesOver_path

/--
[dvd_map_iff_liesOver](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma dvd_map_iff_liesOver_path
  [CommRing A]
  [CommRing B]
  [IsDedekindDomain B]
  [Algebra A B]
  {p : Ideal A}
  {P : Ideal B}
  [hp : p.IsMaximal]
  [hP : P.IsPrime] :
-- imply
  P ∣ Ideal.map (algebraMap A B) p ↔ P.LiesOver p :=
-- proof
  ⟨main, fun h => by haveI := h; exact dvd_map_of_liesOver_path⟩
section RamificationInertiaDef
variable {A : Type*} [CommRing A]
variable {B : Type*} [CommRing B] [Algebra A B]


/--
[dvd_map_iff_liesOver](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev dvd_map_iff_liesOver := @_root_.dvd_map_iff_liesOver_path

/--
[ramificationIdx_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma ramificationIdx_def_path
  [CommRing A]
  [CommRing B]
  [Algebra A B]
  {p : Ideal A}
  {P : Ideal B} :
-- imply
  Ideal.ramificationIdx p P = sSup {n | Ideal.map (algebraMap A B) p ≤ P ^ n} :=
-- proof
  rfl


/--
[ramificationIdx_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev ramificationIdx_def := @_root_.ramificationIdx_def_path

/--
[inertiaDeg_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma inertiaDeg_def_path
  [CommRing A]
  [CommRing B]
  [Algebra A B]
  {p : Ideal A}
  {P : Ideal B}
  [P.LiesOver p] :
-- imply
  Ideal.inertiaDeg p P = finrank (A ⧸ p) (B ⧸ P) :=
-- proof
  Ideal.inertiaDeg_algebraMap p P
end RamificationInertiaDef
section TowerRamification
variable {A : Type*} [CommRing A] [IsDomain A]
variable {B : Type*} [CommRing B] [IsDedekindDomain B]
variable {C : Type*} [CommRing C] [IsDedekindDomain C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]


/--
[inertiaDeg_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev inertiaDeg_def := @_root_.inertiaDeg_def_path

/--
[ramificationIdx_mul_tower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma ramificationIdx_mul_tower_path
  [CommRing A]
  [IsDomain A]
  [CommRing B]
  [IsDedekindDomain B]
  [CommRing C]
  [IsDedekindDomain C]
  [Algebra A B]
  [Algebra B C]
  [Algebra A C]
  [IsScalarTower A B C]
  [Module.IsTorsionFree A B]
  [Module.IsTorsionFree B C]
  {p : Ideal A}
  {P : Ideal B}
  {Q : Ideal C}
  [Q.IsPrime]
  [Q.LiesOver P]
  [P.LiesOver p] :
-- imply
  Ideal.ramificationIdx p Q = Ideal.ramificationIdx p P * Ideal.ramificationIdx P Q :=
-- proof
  Ideal.ramificationIdx_algebra_tower' p P Q
end TowerRamification
section TowerInertia
variable {A : Type*} [CommRing A]
variable {B : Type*} [CommRing B]
variable {C : Type*} [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]


/--
[ramificationIdx_mul_tower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev ramificationIdx_mul_tower := @_root_.ramificationIdx_mul_tower_path

/--
[inertiaDeg_mul_tower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma inertiaDeg_mul_tower_path
  [CommRing A]
  [CommRing B]
  [CommRing C]
  [Algebra A B]
  [Algebra B C]
  [Algebra A C]
  [IsScalarTower A B C]
  {p : Ideal A}
  {P : Ideal B}
  {Q : Ideal C}
  [p.IsMaximal]
  [P.IsMaximal]
  [P.LiesOver p]
  [Q.LiesOver P] :
-- imply
  Ideal.inertiaDeg p Q = Ideal.inertiaDeg p P * Ideal.inertiaDeg P Q :=
-- proof
  Ideal.inertiaDeg_algebra_tower p P Q
end TowerInertia
section TowerMultiplicativity
variable {A : Type*} [CommRing A] [IsDomain A]
variable {B : Type*} [CommRing B] [IsDedekindDomain B]
variable {C : Type*} [CommRing C] [IsDedekindDomain C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]


/--
[inertiaDeg_mul_tower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev inertiaDeg_mul_tower := @_root_.inertiaDeg_mul_tower_path

/--
[ramificationIdx_inertiaDeg_mul_tower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma ramificationIdx_inertiaDeg_mul_tower_path
  [CommRing A]
  [IsDomain A]
  [CommRing B]
  [IsDedekindDomain B]
  [CommRing C]
  [IsDedekindDomain C]
  [Algebra A B]
  [Algebra B C]
  [Algebra A C]
  [IsScalarTower A B C]
  [Module.IsTorsionFree A B]
  [Module.IsTorsionFree B C]
  {p : Ideal A}
  {P : Ideal B}
  {Q : Ideal C}
  [p.IsMaximal]
  [P.IsMaximal]
  [Q.IsPrime]
  [Q.LiesOver P]
  [P.LiesOver p] :
-- imply
  Ideal.ramificationIdx p Q = Ideal.ramificationIdx p P * Ideal.ramificationIdx P Q ∧ Ideal.inertiaDeg p Q = Ideal.inertiaDeg p P * Ideal.inertiaDeg P Q :=
-- proof
  ⟨Ideal.ramificationIdx_algebra_tower' p P Q,
    Ideal.inertiaDeg_algebra_tower p P Q⟩


/--
[ramificationIdx_inertiaDeg_mul_tower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev ramificationIdx_inertiaDeg_mul_tower := @_root_.ramificationIdx_inertiaDeg_mul_tower_path

/--
[lemma_5_30](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma lemma_5_30_path
  [CommRing A]
  [IsDomain A]
  [CommRing B]
  [IsDedekindDomain B]
  [CommRing C]
  [IsDedekindDomain C]
  [Algebra A B]
  [Algebra B C]
  [Algebra A C]
  [IsScalarTower A B C]
  [Module.IsTorsionFree A B]
  [Module.IsTorsionFree B C]
  {p : Ideal A}
  {P : Ideal B}
  {Q : Ideal C}
  [p.IsMaximal]
  [P.IsMaximal]
  [Q.IsPrime]
  [Q.LiesOver P]
  [P.LiesOver p] :
-- imply
  Ideal.ramificationIdx p Q = Ideal.ramificationIdx p P * Ideal.ramificationIdx P Q ∧ Ideal.inertiaDeg p Q = Ideal.inertiaDeg p P * Ideal.inertiaDeg P Q :=
-- proof
  ramificationIdx_inertiaDeg_mul_tower_path p P Q
end TowerMultiplicativity
section IntegralClosureTower


/--
[lemma_5_30](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev lemma_5_30 := @_root_.lemma_5_30_path

/--
[isIntegralClosure_tower_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma isIntegralClosure_tower_top_path
  {A : Type*}
  [CommRing A]
  {B : Type*}
  [CommRing B]
  {C : Type*}
  [CommRing C]
  {M : Type*}
  [CommRing M]
  [Algebra A B]
  [Algebra A M]
  [Algebra B M]
  [Algebra C M]
  [IsScalarTower A B M]
  [IsIntegralClosure C A M]
  [Algebra.IsIntegral A B] :
-- imply
  IsIntegralClosure C B M :=
-- proof
  IsIntegralClosure.tower_top (R := A)


/--
[isIntegralClosure_tower_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev isIntegralClosure_tower_top := @_root_.isIntegralClosure_tower_top_path

/--
[lemma_5_30_integral_closure](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma lemma_5_30_integral_closure_path
  {A : Type*}
  [CommRing A]
  {B : Type*}
  [CommRing B]
  {C : Type*}
  [CommRing C]
  {M : Type*}
  [CommRing M]
  [Algebra A B]
  [Algebra A M]
  [Algebra B M]
  [Algebra C M]
  [IsScalarTower A B M]
  [IsIntegralClosure C A M]
  [Algebra.IsIntegral A B] :
-- imply
  IsIntegralClosure C B M :=
-- proof
  isIntegralClosure_tower_top_path A B C M
end IntegralClosureTower
section QuotientDimension
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {S : Type*} [CommRing S] [IsDomain S] [Algebra R S]
variable (K L : Type*) [Field K] [Field L]
variable [Algebra R K] [IsFractionRing R K]
variable [Algebra S L] [IsFractionRing S L]
variable [Algebra K L] [Algebra R L]
variable [IsScalarTower R K L] [IsScalarTower R S L]
variable [Module.Finite R S]


/--
[lemma_5_30_integral_closure](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev lemma_5_30_integral_closure := @_root_.lemma_5_30_integral_closure_path

/--
[dim_quotient_eq_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma dim_quotient_eq_finrank_path
  [CommRing R]
  [IsDedekindDomain R]
  [CommRing S]
  [IsDomain S]
  [Algebra R S]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R K L]
  [IsScalarTower R S L]
  [Module.Finite R S]
  {p : Ideal R}
  [p.IsMaximal] :
-- imply
  finrank (R ⧸ p) (S ⧸ Ideal.map (algebraMap R S) p) = finrank K L :=
-- proof
  Ideal.finrank_quotient_map p K L
end QuotientDimension
section FundamentalIdentity
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S]
variable (K L : Type*) [Field K] [Field L]
variable [Algebra R K] [IsFractionRing R K]
variable [Algebra S L] [IsFractionRing S L]
variable [Algebra K L] [Algebra R L]
variable [IsScalarTower R S L] [IsScalarTower R K L]
variable [Module.Finite R S]


/--
[dim_quotient_eq_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev dim_quotient_eq_finrank := @_root_.dim_quotient_eq_finrank_path

/--
[sum_ef_eq_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma sum_ef_eq_degree_path
  [CommRing R]
  [IsDedekindDomain R]
  {S : Type*}
  [CommRing S]
  [IsDedekindDomain S]
  [Algebra R S]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R S L]
  [IsScalarTower R K L]
  [Module.Finite R S]
  {p : Ideal R}
  [p.IsMaximal]
-- given
  (hp0 : p ≠ ⊥) :
-- imply
  ∑ P ∈ primesOverFinset p S, Ideal.ramificationIdx p P * Ideal.inertiaDeg p P = finrank K L :=
-- proof
  Ideal.sum_ramification_inertia S K L hp0
end FundamentalIdentity
section RamificationBounds
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S]
variable (K L : Type*) [Field K] [Field L]
variable [Algebra R K] [IsFractionRing R K]
variable [Algebra S L] [IsFractionRing S L]
variable [Algebra K L] [Algebra R L]
variable [IsScalarTower R S L] [IsScalarTower R K L]
variable [Module.Finite R S]
variable [NoZeroSMulDivisors R S]


/--
[sum_ef_eq_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev sum_ef_eq_degree := @_root_.sum_ef_eq_degree_path

/--
[ramificationIdx_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma ramificationIdx_pos_path
  [CommRing R]
  [IsDedekindDomain R]
  {S : Type*}
  [CommRing S]
  [IsDedekindDomain S]
  [Algebra R S]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R S L]
  [IsScalarTower R K L]
  [Module.Finite R S]
  [NoZeroSMulDivisors R S]
  {p : Ideal R}
  [p.IsMaximal]
  {P : Ideal S}
  [P.IsPrime]
  [P.LiesOver p]
-- given
  (hp0 : p ≠ ⊥) :
-- imply
  1 ≤ Ideal.ramificationIdx p P :=
-- proof
  Nat.pos_iff_ne_zero.mpr (Ideal.IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver P hp0)


/--
[ramificationIdx_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev ramificationIdx_pos := @_root_.ramificationIdx_pos_path

/--
[ramificationIdx_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma ramificationIdx_le_path
  [CommRing R]
  [IsDedekindDomain R]
  {S : Type*}
  [CommRing S]
  [IsDedekindDomain S]
  [Algebra R S]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R S L]
  [IsScalarTower R K L]
  [Module.Finite R S]
  [NoZeroSMulDivisors R S]
  {p : Ideal R}
  [p.IsMaximal]
  {P : Ideal S}
  [P.IsPrime]
  [P.LiesOver p] :
-- imply
  Ideal.ramificationIdx p P ≤ finrank K L :=
-- proof
  Ideal.ramificationIdx_le_finrank S K L P


/--
[ramificationIdx_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev ramificationIdx_le := @_root_.ramificationIdx_le_path

/--
[inertiaDeg_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma inertiaDeg_pos_path
  [CommRing R]
  [IsDedekindDomain R]
  {S : Type*}
  [CommRing S]
  [IsDedekindDomain S]
  [Algebra R S]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R S L]
  [IsScalarTower R K L]
  [Module.Finite R S]
  [NoZeroSMulDivisors R S]
  {p : Ideal R}
  [p.IsMaximal]
  {P : Ideal S}
  [P.IsPrime]
  [P.LiesOver p] :
-- imply
  1 ≤ Ideal.inertiaDeg p P :=
-- proof
  Ideal.inertiaDeg_pos p P


/--
[inertiaDeg_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev inertiaDeg_pos := @_root_.inertiaDeg_pos_path

/--
[inertiaDeg_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma inertiaDeg_le_path
  [CommRing R]
  [IsDedekindDomain R]
  {S : Type*}
  [CommRing S]
  [IsDedekindDomain S]
  [Algebra R S]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R S L]
  [IsScalarTower R K L]
  [Module.Finite R S]
  [NoZeroSMulDivisors R S]
  {p : Ideal R}
  [p.IsMaximal]
  {P : Ideal S}
  [P.IsPrime]
  [P.LiesOver p]
-- given
  (hp0 : p ≠ ⊥) :
-- imply
  Ideal.inertiaDeg p P ≤ finrank K L :=
-- proof
  Ideal.inertiaDeg_le_finrank S K L P hp0


/--
[inertiaDeg_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev inertiaDeg_le := @_root_.inertiaDeg_le_path

/--
[card_primes_over_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma card_primes_over_pos_path
  [CommRing R]
  [IsDedekindDomain R]
  {S : Type*}
  [CommRing S]
  [IsDedekindDomain S]
  [Algebra R S]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R S L]
  [IsScalarTower R K L]
  [Module.Finite R S]
  [NoZeroSMulDivisors R S]
  {p : Ideal R}
  [p.IsMaximal]
-- given
  (hp0 : p ≠ ⊥) :
-- imply
  1 ≤ Finset.card (primesOverFinset p S) := by
-- proof
  rw [Finset.one_le_card]
  obtain ⟨⟨Q, hQ⟩⟩ : Nonempty (Ideal.primesOver p S) := Ideal.nonempty_primesOver p
  exact ⟨Q, (mem_primesOverFinset_iff hp0 _).mpr hQ⟩


/--
[card_primes_over_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
public abbrev card_primes_over_pos := @_root_.card_primes_over_pos_path

/--
[card_primes_over_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/PrimeSplitting.lean)
-/
@[path]
private lemma card_primes_over_le_path
  [CommRing R]
  [IsDedekindDomain R]
  {S : Type*}
  [CommRing S]
  [IsDedekindDomain S]
  [Algebra R S]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R S L]
  [IsScalarTower R K L]
  [Module.Finite R S]
  [NoZeroSMulDivisors R S]
  {p : Ideal R}
  [p.IsMaximal]
-- given
  (hp0 : p ≠ ⊥) :
-- imply
  Finset.card (primesOverFinset p S) ≤ finrank K L :=
-- proof
  Ideal.card_primesOverFinset_le_finrank S K L hp0
end RamificationBounds
section SplittingTerminology
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
variable {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra A B]
variable (K L : Type*) [Field K] [Field L]
variable [Algebra A K] [IsFractionRing A K]
variable [Algebra B L] [IsFractionRing B L]
variable [Algebra K L] [Algebra A L]
variable [IsScalarTower A B L] [IsScalarTower A K L]
variable [Module.Finite A B]


-- created on 2026-10-23
-- updated on 2026-12-30