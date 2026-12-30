module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Ideal Polynomial UniqueFactorizationMonoid KummerDedekind NumberField
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[inertiaDeg_eq_natDegree_lift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/KummerInertiaDeg.lean)
-/
@[path]
private lemma main
  [Field K]
  [NumberField K]
  {p : ℕ} [Fact (Nat.Prime p)]
  {θ : 𝓞 K}
  {Q : ℤ[X]}
-- given
  (hp : ¬ p ∣ RingOfIntegers.exponent θ)
  (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p) :
-- imply
  inertiaDeg ((Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
      ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩ : Ideal (𝓞 K)) ℤ =
    (Q.map (Int.castRingHom (ZMod p))).natDegree :=
-- proof
  NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hp hQ


/--
[inertiaDeg_eq_natDegree_lift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/KummerInertiaDeg.lean)
-/
public abbrev DedekindKummer.inertiaDeg_eq_natDegree_lift := @_root_.main



/--
[ramificationIdx_eq_multiplicity_lift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/KummerInertiaDeg.lean)
-/
@[path]
private lemma ramificationIdx_eq_multiplicity_lift_path
  [Field K]
  [NumberField K]
  {p : ℕ} [Fact (Nat.Prime p)]
  {θ : 𝓞 K}
  {Q : ℤ[X]}
-- given
  (hp : ¬ p ∣ RingOfIntegers.exponent θ)
  (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p) :
-- imply
  ramificationIdx ((Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
      ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩ : Ideal (𝓞 K)) ℤ =
    multiplicity (Q.map (Int.castRingHom (ZMod p)))
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) :=
-- proof
  NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply hp hQ


/--
[ramificationIdx_eq_multiplicity_lift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/KummerInertiaDeg.lean)
-/
public abbrev DedekindKummer.ramificationIdx_eq_multiplicity_lift := @_root_.ramificationIdx_eq_multiplicity_lift_path



/--
[prime_eq_span_pair](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/KummerInertiaDeg.lean)
-/
@[path]
private lemma prime_eq_span_pair_path
  [Field K]
  [NumberField K]
  {p : ℕ} [Fact (Nat.Prime p)]
  {θ : 𝓞 K}
  {Q : ℤ[X]}
-- given
  (hp : ¬ p ∣ RingOfIntegers.exponent θ)
  (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p) :
-- imply
  ((Ideal.primesOverSpanEquivMonicFactorsMod hp).symm ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩ : Ideal (𝓞 K)) = span {(p : 𝓞 K), aeval θ Q} :=
-- proof
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hp hQ


/--
[prime_eq_span_pair](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/KummerInertiaDeg.lean)
-/
public abbrev DedekindKummer.prime_eq_span_pair := @_root_.prime_eq_span_pair_path



/--
[kummer_inertiaDeg_ramificationIdx_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/KummerInertiaDeg.lean)
-/
@[path]
private lemma kummer_inertiaDeg_ramificationIdx_prime_path
  [Field K]
  [NumberField K]
  {p : ℕ} [Fact (Nat.Prime p)]
  {θ : 𝓞 K}
  {Q : ℤ[X]}
-- given
  (hp : ¬ p ∣ RingOfIntegers.exponent θ)
  (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p) :
-- imply
  inertiaDeg ((Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
      ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩ : Ideal (𝓞 K)) ℤ =
    (Q.map (Int.castRingHom (ZMod p))).natDegree ∧
      ramificationIdx ((Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
        ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩ : Ideal (𝓞 K)) ℤ =
    multiplicity (Q.map (Int.castRingHom (ZMod p)))
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) ∧
      ((Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
        ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩ : Ideal (𝓞 K)) =
    span {(p : 𝓞 K), aeval θ Q} :=
-- proof
  ⟨main hp hQ,
    ramificationIdx_eq_multiplicity_lift_path hp hQ,
    prime_eq_span_pair_path hp hQ⟩


-- created on 2026-10-23
-- updated on 2026-12-30