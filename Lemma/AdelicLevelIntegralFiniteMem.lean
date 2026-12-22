module
public import Structure.NumberField_AdelicLevel
public import Initialize.Tactic.Attr.Basic
import all Structure.NumberField_AdelicLevel
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open NumberField IsDedekindDomain


@[path]
private lemma main :
-- imply
  ∀ (K : Type) [Field K] [NumberField K] (x : FiniteAdeleRing (𝓞 K) K),
  x ∈ NumberField.AdelicLevel.integralFiniteAdeles (𝓞 K) K ↔
    ∀ v : HeightOneSpectrum (𝓞 K), x v ∈ v.adicCompletionIntegers K := by
-- proof
  intro K _ _ x
  rfl

public abbrev NumberField.AdelicLevel.integralFiniteAdeles_mem_iff
  (K : Type) [Field K] [NumberField K] (x : FiniteAdeleRing (𝓞 K) K) :
  x ∈ NumberField.AdelicLevel.integralFiniteAdeles (𝓞 K) K ↔
    ∀ v : HeightOneSpectrum (𝓞 K), x v ∈ v.adicCompletionIntegers K :=
  main K x


-- created on 2026-12-21
