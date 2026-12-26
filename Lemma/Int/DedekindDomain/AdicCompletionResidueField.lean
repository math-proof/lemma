module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.RingTheory.DedekindDomain.AdicCompletionResidueField.Part2
open scoped Valued
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
public section


/--
[ker_completionResidueMap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DedekindDomain/AdicCompletionResidueField.lean)
-/
@[path]
private lemma ker_completionResidueMap_eq
  [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {𝔭 : HeightOneSpectrum A} :
-- imply
  RingHom.ker (𝔭.completionResidueMap (K := K)) = 𝔭.asIdeal := by
-- proof
  apply IsDedekindDomain.HeightOneSpectrum.ker_completionResidueMap 𝔭

/--
[surjective_completionResidueMap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/DedekindDomain/AdicCompletionResidueField.lean)
-/
@[path]
private lemma surjective_completionResidueMap_eq
  [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {𝔭 : HeightOneSpectrum A} :
-- imply
  Function.Surjective (𝔭.completionResidueMap (K := K)) := by
-- proof
  apply IsDedekindDomain.HeightOneSpectrum.surjective_completionResidueMap 𝔭


-- created on 2026-10-20
-- updated on 2026-12-26
