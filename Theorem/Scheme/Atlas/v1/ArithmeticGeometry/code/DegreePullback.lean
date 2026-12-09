module

public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.DegreePullback

public section

open Ideal Module Finset


/--
[degree_pullback_eq_mul_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/DegreePullback.lean)
-/
public theorem degree_pullback_eq_mul_degree
  {k : Type*}
  [Field k]
  {R : Type*}
  [CommRing R]
  [IsDedekindDomain R]
  [Algebra k R]
  {S : Type*}
  [CommRing S]
  [IsDedekindDomain S]
  [Algebra R S]
  [Algebra k S]
  [IsScalarTower k R S]
  [Module.IsTorsionFree R S]
  {K : Type*}
  [Field K]
  [Algebra R K]
  [IsFractionRing R K]
  {L : Type*}
  [Field L]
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
  pullbackDivisorDegree k R S p = Module.finrank K L * closedPointDegree k R p := by
-- proof
  unfold pullbackDivisorDegree closedPointDegree
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  have step1 : ∀ P ∈ primesOverFinset p S,
    P.ramificationIdx R * finrank k (S ⧸ P) =
    P.ramificationIdx R * p.inertiaDeg' P * finrank k (R ⧸ p) := by
    intro P hP
    have hPprime : P.IsPrime := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 S).mp hP).1
    have hPliesOver : P.LiesOver p := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 S).mp hP).2
    haveI : P.LiesOver p := hPliesOver
    haveI : P.IsPrime := hPprime
    have htower : finrank k (S ⧸ P) = finrank (R ⧸ p) (S ⧸ P) * finrank k (R ⧸ p) :=
      (finrank_mul_finrank k (R ⧸ p) (S ⧸ P)).symm ▸ (mul_comm _ _)
    rw [htower, Ideal.inertiaDeg'_algebraMap, mul_assoc]
  rw [Finset.sum_congr rfl step1]
  rw [← Finset.sum_mul]
  have hsum : ∑ P ∈ primesOverFinset p S, P.ramificationIdx R * p.inertiaDeg' P =
      Module.finrank K L := by
    have hconv : ∀ P ∈ primesOverFinset p S,
        p.ramificationIdx' P * p.inertiaDeg' P = P.ramificationIdx R * p.inertiaDeg' P := by
      intro P hP
      have hPprime : P.IsPrime := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 S).mp hP).1
      have hPliesOver : P.LiesOver p := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 S).mp hP).2
      haveI : P.LiesOver p := hPliesOver
      haveI : P.IsPrime := hPprime
      rw [Ideal.ramificationIdx'_eq_ramificationIdx p P hp0]
    rw [← Finset.sum_congr rfl hconv]
    exact Ideal.sum_ramification_inertia S K L hp0
  rw [hsum]


-- created on 2026-10-23
