module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.NumberField.PartialDedekindZeta
open NumberField
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[partialDedekindZeta_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/PartialDedekindZeta.lean)
-/
@[path]
private lemma main
  [Field K] [NumberField K]
  {s : ℂ} :
-- imply
  partialDedekindZeta K ∅ s = 1 := by
-- proof
  simp [partialDedekindZeta]


/--
[partialDedekindZeta_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/PartialDedekindZeta.lean)
-/
public abbrev NumberField.partialDedekindZeta_empty := @_root_.main



/--
[partialDedekindZeta_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/PartialDedekindZeta.lean)
-/
@[path]
private lemma partialDedekindZeta_singleton_path
  [Field K] [NumberField K]
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers K)}
  {s : ℂ} :
-- imply
  partialDedekindZeta K {𝔭} s =
      (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s))⁻¹ := by
-- proof
  simp [partialDedekindZeta]


-- created on 2026-10-20
-- updated on 2026-12-30