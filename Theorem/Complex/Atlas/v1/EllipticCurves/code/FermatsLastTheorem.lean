module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.FermatsLastTheorem.Part3
@[expose] public section
open FLT


namespace FLT

/-- Least absolute discriminant among integral Weierstrass models of the curve. -/
noncomputable def minimalDiscriminantAbs (E : EllipticCurveOverQ) : ℕ :=
  sInf {n : ℕ | ∃ (W : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ),
    W.baseChange ℚ = C • E.val ∧ W.Δ.natAbs = n}

/-- The Atlas convention takes the radical of the absolute minimal discriminant. -/
noncomputable def conductor (E : EllipticCurveOverQ) : ℕ :=
  UniqueFactorizationMonoid.radical (minimalDiscriminantAbs E)

/-- Product of the conductor primes removed by the level-lowering formula. -/
noncomputable def ribetLevelDivisor (E : EllipticCurveOverQ) (ℓ : ℕ) : ℕ :=
  (Nat.primeFactors (conductor E)).prod fun p =>
    if (emultiplicity (p : ℕ) (conductor E) = 1) ∧
      (ℓ ∣ (emultiplicity (p : ℤ) (minimalDiscriminantAbs E : ℤ)).toNat)
    then p else 1

theorem conductor_pos (E : EllipticCurveOverQ) : conductor E > 0 :=
  Nat.radical_pos _

theorem ribetLevelDivisor_dvd (E : EllipticCurveOverQ) (ℓ : ℕ) :
  ribetLevelDivisor E ℓ ∣ conductor E := by
  simp only [ribetLevelDivisor]
  apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  split_ifs <;> simp

theorem ribetLevelDivisor_pos (E : EllipticCurveOverQ) (ℓ : ℕ) :
  0 < ribetLevelDivisor E ℓ :=
  Nat.pos_of_dvd_of_pos (ribetLevelDivisor_dvd E ℓ) (conductor_pos E)

end FLT

noncomputable def EllipticCurve.conductor (E : FLT.EllipticCurveOverQ) : ℕ := FLT.conductor E

theorem EllipticCurve.conductor_pos (E : FLT.EllipticCurveOverQ) :
  EllipticCurve.conductor E > 0 :=
  FLT.conductor_pos E

/--
[conductor_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/FermatsLastTheorem.lean)
-/
@[path]
private lemma conductor_pos_eq
  {E : EllipticCurveOverQ} :
-- imply
  conductor E > 0 :=
-- proof
  FLT.conductor_pos E

/--
[ribetLevelDivisor_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/FermatsLastTheorem.lean)
-/
@[path]
private lemma ribetLevelDivisor_dvd_eq
  {E : EllipticCurveOverQ}
  {ℓ : ℕ} :
-- imply
  ribetLevelDivisor E ℓ ∣ conductor E :=
-- proof
  FLT.ribetLevelDivisor_dvd E ℓ

/--
[ribetLevelDivisor_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/FermatsLastTheorem.lean)
-/
@[path]
private lemma ribetLevelDivisor_pos_eq
  {E : EllipticCurveOverQ}
  {ℓ : ℕ} :
-- imply
  0 < ribetLevelDivisor E ℓ :=
-- proof
  FLT.ribetLevelDivisor_pos E ℓ

/--
[conductor_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/FermatsLastTheorem.lean)
-/
@[path]
private lemma conductor_pos_eq_2
  {E : FLT.EllipticCurveOverQ} :
-- imply
  EllipticCurve.conductor E > 0 :=
-- proof
  EllipticCurve.conductor_pos E

end
