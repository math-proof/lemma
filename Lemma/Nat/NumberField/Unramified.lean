module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.NumberField.Unramified.Part2
open NumberField
open Localization
open IsUnramifiedIn
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isUnramifiedIn_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
@[path]
private lemma main
  [Field L] [NumberField L]
  {E F : IntermediateField ℚ L}
  {𝔭 : Ideal ℤ}
-- given
  (hEF : E ≤ F)
  (hF : Algebra.IsUnramifiedIn (𝓞 F) 𝔭) :
-- imply
  Algebra.IsUnramifiedIn (𝓞 E) 𝔭 := by
-- proof
  let _alg : Algebra E F := (IntermediateField.inclusion hEF).toAlgebra
  intro P hP hPE
  obtain ⟨Q, _, hQprime, hQP⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 F) P ⊥
      (Ideal.comap_bot_le_of_injective _
        (NumberField.RingOfIntegers.algebraMap.injective E F))
  have hQP' : Q.LiesOver P := ⟨hQP.symm⟩
  have hQp : Q.LiesOver 𝔭 := ⟨by rw [hPE.over, hQP'.over, Ideal.under_under]⟩
  have hQ : Algebra.IsUnramifiedAt ℤ Q := hF Q hQprime hQp
  let _ : Q.IsPrime := hQprime
  let _ : Q.LiesOver P := hQP'
  let _ : Algebra.IsUnramifiedAt ℤ Q := hQ
  exact Algebra.IsUnramifiedAt.of_liesOver ℤ P Q


/--
[isUnramifiedIn_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
public abbrev NumberField.isUnramifiedIn_mono := @_root_.main


/--
[semilocalizationToAtPrime_mk'_eq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
@[path]
private lemma semilocalizationToAtPrime_mk'_eq_iff_path
  [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  {p : Ideal R} [p.IsPrime]
  {Q : Ideal T} [Q.IsPrime] [Q.LiesOver p]
  {x : S}
  {y : Algebra.algebraMapSubmonoid S p.primeCompl}
  {z : Localization.AtPrime Q} :
-- imply
  semilocalizationToAtPrime p Q
    (IsLocalization.mk'
    (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) x y) = z ↔
    algebraMap S (Localization.AtPrime Q) x =
    algebraMap S (Localization.AtPrime Q) y * z := by
-- proof
  rw [semilocalizationToAtPrime, IsLocalization.liftAlgHom_apply,
    IsLocalization.lift_mk'_spec]
  change algebraMap S (Localization.AtPrime Q) x =
    algebraMap S (Localization.AtPrime Q) y * z ↔ _
  rfl
variable {L : Type*} [Field L] [NumberField L]


/--
[semilocalizationToAtPrime_mk'_eq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
public abbrev Localization.semilocalizationToAtPrime_mk'_eq_iff := @_root_.semilocalizationToAtPrime_mk'_eq_iff_path


/--
[normalizedTensorToCompositumAtPrime_equiv_tmul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
@[path]
private lemma normalizedTensorToCompositumAtPrime_equiv_tmul_path
  [Field L] [NumberField L]
  {E F : IntermediateField ℚ L}
  {p : Ideal ℤ} [p.IsPrime]
  {Q : Ideal (𝓞 (E ⊔ F : IntermediateField ℚ L))} [Q.IsPrime] [Q.LiesOver p]
  {x : Localization (Algebra.algebraMapSubmonoid (𝓞 F) p.primeCompl)}
  {y : Localization (Algebra.algebraMapSubmonoid (𝓞 E) p.primeCompl)}
-- given
  (h : Algebra.IsUnramifiedIn (𝓞 F) p) :
-- imply
  let R := Localization.AtPrime p
  let S_F := Localization (Algebra.algebraMapSubmonoid (𝓞 F) p.primeCompl)
  let S_E := Localization (Algebra.algebraMapSubmonoid (𝓞 E) p.primeCompl)
  let M := (E ⊔ F : IntermediateField ℚ L)
  letI _algE : Algebra E M := (IntermediateField.inclusion le_sup_left).toAlgebra
  letI _algF : Algebra F M := (IntermediateField.inclusion le_sup_right).toAlgebra
  let T := Localization.AtPrime Q
  letI : Algebra R T := Localization.AtPrime.algebraOfLiesOver p Q
  let fF : S_F →ₐ[𝓞 F] T := Localization.semilocalizationToAtPrime p Q
  let fE : S_E →ₐ[𝓞 E] T := Localization.semilocalizationToAtPrime p Q
  let e := tensorProductLocalizationEquivIntegralClosure (E := E) (F := F) p h
  normalizedTensorToCompositumAtPrime E F p h Q (e (x ⊗ₜ[R] y)) =
    fF x * fE y := by
-- proof
  dsimp
  simp [normalizedTensorToCompositumAtPrime]
  congr 1


/--
[normalizedTensorToCompositumAtPrime_equiv_tmul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
public abbrev NumberField.IsUnramifiedIn.NumberField.IsUnramifiedIn.normalizedTensorToCompositumAtPrime_equiv_tmul := @_root_.normalizedTensorToCompositumAtPrime_equiv_tmul_path


/--
[normalizedTensorToCompositumAtPrime_ker_isPrime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
@[path]
private lemma normalizedTensorToCompositumAtPrime_ker_isPrime_path
  [Field L] [NumberField L]
  {E F : IntermediateField ℚ L}
  {p : Ideal ℤ} [p.IsPrime]
  {Q : Ideal (𝓞 (E ⊔ F : IntermediateField ℚ L))} [Q.IsPrime] [Q.LiesOver p]
-- given
  (h : Algebra.IsUnramifiedIn (𝓞 F) p) :
-- imply
  let R := Localization.AtPrime p
  let T := Localization.AtPrime Q
  letI : Algebra R T := Localization.AtPrime.algebraOfLiesOver p Q
  (RingHom.ker (normalizedTensorToCompositumAtPrime E F p h Q).toRingHom).IsPrime := by
-- proof
  dsimp
  exact RingHom.ker_isPrime _


/--
[normalizedTensorToCompositumAtPrime_ker_isPrime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
public abbrev NumberField.IsUnramifiedIn.NumberField.IsUnramifiedIn.normalizedTensorToCompositumAtPrime_ker_isPrime := @_root_.normalizedTensorToCompositumAtPrime_ker_isPrime_path


/--
[normalizedTensorCompositumPrime_mem_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
@[path]
private lemma normalizedTensorCompositumPrime_mem_iff_path
  [Field L] [NumberField L]
  {E F : IntermediateField ℚ L}
  {p : Ideal ℤ} [p.IsPrime]
  {Q : Ideal (𝓞 (E ⊔ F : IntermediateField ℚ L))} [Q.IsPrime] [Q.LiesOver p]
  {x : integralClosure (Localization (Algebra.algebraMapSubmonoid (𝓞 F) p.primeCompl)) (TensorProduct (Localization.AtPrime p) (Localization (Algebra.algebraMapSubmonoid (𝓞 F) p.primeCompl)) (FractionRing (𝓞 E)))}
-- given
  (h : Algebra.IsUnramifiedIn (𝓞 F) p) :
-- imply
  x ∈ normalizedTensorCompositumPrime E F p h Q ↔
    normalizedTensorToCompositumAtPrime E F p h Q x ∈
    IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
-- proof
  unfold normalizedTensorCompositumPrime
  rfl


/--
[normalizedTensorCompositumPrime_mem_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
public abbrev NumberField.IsUnramifiedIn.NumberField.IsUnramifiedIn.normalizedTensorCompositumPrime_mem_iff := @_root_.normalizedTensorCompositumPrime_mem_iff_path


/--
[normalizedTensorToCompositumAtPrime_ker_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
@[path]
private lemma normalizedTensorToCompositumAtPrime_ker_le_path
  [Field L] [NumberField L]
  {E F : IntermediateField ℚ L}
  {p : Ideal ℤ} [p.IsPrime]
  {Q : Ideal (𝓞 (E ⊔ F : IntermediateField ℚ L))} [Q.IsPrime] [Q.LiesOver p]
-- given
  (h : Algebra.IsUnramifiedIn (𝓞 F) p) :
-- imply
  let R := Localization.AtPrime p
  let T := Localization.AtPrime Q
  letI : Algebra R T := Localization.AtPrime.algebraOfLiesOver p Q
  RingHom.ker (normalizedTensorToCompositumAtPrime E F p h Q).toRingHom ≤
    normalizedTensorCompositumPrime E F p h Q := by
-- proof
  unfold normalizedTensorCompositumPrime
  exact Ideal.ker_le_comap _


/--
[normalizedTensorToCompositumAtPrime_ker_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
public abbrev NumberField.IsUnramifiedIn.NumberField.IsUnramifiedIn.normalizedTensorToCompositumAtPrime_ker_le := @_root_.normalizedTensorToCompositumAtPrime_ker_le_path


/--
[normalizedTensorLocalizationToCompositumAtPrime_algebraMap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
@[path]
private lemma normalizedTensorLocalizationToCompositumAtPrime_algebraMap_path
  [Field L] [NumberField L]
  {E F : IntermediateField ℚ L}
  {p : Ideal ℤ} [p.IsPrime]
  {Q : Ideal (𝓞 (E ⊔ F : IntermediateField ℚ L))} [Q.IsPrime] [Q.LiesOver p]
  {x : integralClosure (Localization (Algebra.algebraMapSubmonoid (𝓞 F) p.primeCompl)) (TensorProduct (Localization.AtPrime p) (Localization (Algebra.algebraMapSubmonoid (𝓞 F) p.primeCompl)) (FractionRing (𝓞 E)))}
-- given
  (h : Algebra.IsUnramifiedIn (𝓞 F) p) :
-- imply
  normalizedTensorLocalizationToCompositumAtPrime E F p h Q
    (algebraMap _ _ x) =
    normalizedTensorToCompositumAtPrime E F p h Q x := by
-- proof
  unfold normalizedTensorLocalizationToCompositumAtPrime
  rw [IsLocalization.lift_eq]
  rfl


/--
[normalizedTensorLocalizationToCompositumAtPrime_algebraMap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
public abbrev NumberField.IsUnramifiedIn.NumberField.IsUnramifiedIn.normalizedTensorLocalizationToCompositumAtPrime_algebraMap := @_root_.normalizedTensorLocalizationToCompositumAtPrime_algebraMap_path


/--
[normalizedTensorLocalizationToCompositumAtPrime_mk'_spec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
@[path]
private lemma normalizedTensorLocalizationToCompositumAtPrime_mk'_spec_path
  [Field L] [NumberField L]
  {E F : IntermediateField ℚ L}
  {p : Ideal ℤ} [p.IsPrime]
  {Q : Ideal (𝓞 (E ⊔ F : IntermediateField ℚ L))} [Q.IsPrime] [Q.LiesOver p]
-- given
  (h : Algebra.IsUnramifiedIn (𝓞 F) p)
  {x : integralClosure (Localization (Algebra.algebraMapSubmonoid (𝓞 F) p.primeCompl)) (TensorProduct (Localization.AtPrime p) (Localization (Algebra.algebraMapSubmonoid (𝓞 F) p.primeCompl)) (FractionRing (𝓞 E)))}
  {y : (normalizedTensorCompositumPrime E F p h Q).primeCompl}
  {v : Localization.AtPrime Q} :
-- imply
  normalizedTensorLocalizationToCompositumAtPrime E F p h Q
    (IsLocalization.mk'
    (Localization.AtPrime (normalizedTensorCompositumPrime E F p h Q)) x y) =
    v ↔
    normalizedTensorToCompositumAtPrime E F p h Q x =
    normalizedTensorToCompositumAtPrime E F p h Q ↑y * v := by
-- proof
  unfold normalizedTensorLocalizationToCompositumAtPrime
  rw [IsLocalization.lift_mk'_spec]
  exact Iff.rfl


/--
[normalizedTensorLocalizationToCompositumAtPrime_mk'_spec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
public abbrev NumberField.IsUnramifiedIn.NumberField.IsUnramifiedIn.normalizedTensorLocalizationToCompositumAtPrime_mk'_spec := @_root_.normalizedTensorLocalizationToCompositumAtPrime_mk'_spec_path


/--
[IsUnramifiedIn.etale_localization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
@[path]
private lemma IsUnramifiedIn_etale_localization_eq_path
  [Field L] [NumberField L] [Field K] [NumberField K]
  {p : Ideal ℤ} [p.IsPrime]
-- given
  (h : Algebra.IsUnramifiedIn (𝓞 K) p) :
-- imply
  Algebra.Etale (Localization.AtPrime p)
    (Localization (Algebra.algebraMapSubmonoid (𝓞 K) p.primeCompl)) := by
-- proof
  apply NumberField.IsUnramifiedIn.etale_localization p h


/--
[IsUnramifiedIn.etale_localization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
public abbrev NumberField.IsUnramifiedIn_etale_localization_eq := @_root_.IsUnramifiedIn_etale_localization_eq_path

/--
[normalizedTensorCompositumPrime_isPrime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Unramified.lean)
-/
@[path]
private lemma normalizedTensorCompositumPrime_isPrime_eq_path
  [Field L] [NumberField L]
  {E F : IntermediateField ℚ L}
  {p : Ideal ℤ} [p.IsPrime]
  {Q : Ideal (𝓞 (E ⊔ F : IntermediateField ℚ L))} [Q.IsPrime] [Q.LiesOver p]
-- given
  (h : Algebra.IsUnramifiedIn (𝓞 F) p) :
-- imply
  (normalizedTensorCompositumPrime E F p h Q).IsPrime := by
-- proof
  apply NumberField.IsUnramifiedIn.normalizedTensorCompositumPrime_isPrime E F p h Q


-- created on 2026-10-20
-- updated on 2026-12-30