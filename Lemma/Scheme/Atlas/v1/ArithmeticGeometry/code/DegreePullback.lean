import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.ArithmeticGeometry.code.DegreePullback
open Ideal Module Finset


/--
[degree_pullback_eq_mul_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/DegreePullback.lean)
-/
@[path]
private lemma degree_pullback_eq_mul_degree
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
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
