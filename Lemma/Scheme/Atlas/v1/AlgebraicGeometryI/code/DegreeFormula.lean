module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Ideal Module
set_option linter.deprecated false


/--
[DegreeFormula.sum_sub_ones](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeFormula.lean)
-/
@[path]
private lemma main
  {s : Finset ι}
  {f : ι → ℕ}
-- given
  (hf : ∀ x ∈ s, f x ≥ 1) :
-- imply
  s.sum (fun x => f x - 1) = s.sum f - s.card := by
-- proof
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp only [Finset.sum_cons, Finset.card_cons]
    have ha : f a ≥ 1 := hf a (s.mem_cons_self a)
    have hs : ∀ x ∈ s, f x ≥ 1 := fun x hx => hf x (Finset.mem_cons.mpr (Or.inr hx))
    rw [ih hs]
    have hle : s.card ≤ s.sum f := by
      simpa using Finset.sum_le_sum (fun x hx => hs x hx)
    have h1 : f a - 1 + (s.sum f - s.card) = f a + s.sum f - s.card - 1 := by omega
    have h2 : f a + s.sum f - (s.card + 1) = f a + s.sum f - s.card - 1 := by omega
    linarith

/--
[cor27_fundamental_identity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeFormula.lean)
-/
@[path]
private lemma fundamental_identity
  [CommRing A]
  [CommRing B]
  [Field K]
  [Field L]
  [IsDedekindDomain A]
  [IsDedekindDomain B]
  [Algebra A B]
  [Module.Finite A B]
  [Algebra A K]
  [IsFractionRing A K]
  [Algebra B L]
  [IsFractionRing B L]
  [Algebra K L]
  [Algebra A L]
  [IsScalarTower A B L]
  [IsScalarTower A K L]
  {𝔭 : Ideal A} [𝔭.IsPrime]
-- given
  (h𝔭 : 𝔭 ≠ ⊥) :
-- imply
  (IsDedekindDomain.primesOverFinset 𝔭 B).sum (fun 𝔔 => 𝔭.ramificationIdx' 𝔔 * 𝔭.inertiaDeg' 𝔔) = Module.finrank K L := by
-- proof
  have h𝔭max : 𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal h𝔭
  exact Ideal.sum_ramification_inertia B K L h𝔭

/--
[cor27_ramification_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeFormula.lean)
-/
@[path]
private lemma ramification_formula
  [CommRing A]
  [CommRing B]
  [Field K]
  [Field L]
  [IsDedekindDomain A]
  [IsDedekindDomain B]
  [Algebra A B]
  [Module.Finite A B]
  [NoZeroSMulDivisors A B]
  [Algebra A K]
  [IsFractionRing A K]
  [Algebra B L]
  [IsFractionRing B L]
  [Algebra K L]
  [Algebra A L]
  [IsScalarTower A B L]
  [IsScalarTower A K L]
  {𝔭 : Ideal A} [𝔭.IsPrime]
-- given
  (h𝔭 : 𝔭 ≠ ⊥)
  (hf : ∀ 𝔔 ∈ IsDedekindDomain.primesOverFinset 𝔭 B, 𝔭.inertiaDeg' 𝔔 = 1) :
-- imply
  (IsDedekindDomain.primesOverFinset 𝔭 B).sum (fun 𝔔 => 𝔭.ramificationIdx' 𝔔 - 1) = Module.finrank K L - (IsDedekindDomain.primesOverFinset 𝔭 B).card := by
-- proof
  have h𝔭max : 𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal h𝔭
  have hfund := Ideal.sum_ramification_inertia B K L h𝔭
  have hsimp : ∀ 𝔔 ∈ IsDedekindDomain.primesOverFinset 𝔭 B,
    𝔭.ramificationIdx' 𝔔 * 𝔭.inertiaDeg' 𝔔 = 𝔭.ramificationIdx' 𝔔 := by
    intro 𝔔 h𝔔; rw [hf 𝔔 h𝔔, Nat.mul_one]
  rw [Finset.sum_congr rfl hsimp] at hfund
  rw [main]
  ·
    omega
  ·
    intro 𝔔 h𝔔
    have hmap : Ideal.map (algebraMap A B) 𝔭 ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot h𝔭
    have h𝔔mem := (IsDedekindDomain.mem_primesOverFinset_iff h𝔭 B).mp h𝔔
    exact Nat.one_le_iff_ne_zero.mpr
      (IsDedekindDomain.ramificationIdx'_ne_zero hmap h𝔔mem.1
        (Ideal.map_le_iff_le_comap.mpr (h𝔔mem.2.over ▸ le_refl _)))


-- created on 2026-10-23
-- updated on 2026-12-14
