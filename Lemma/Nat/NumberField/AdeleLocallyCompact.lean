module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Def.RingTheory.DedekindDomain.AdicCompletionResidueField.Part2
public import Lemma.Int.DedekindDomain.AdicCompletionResidueField
public import Mathlib.Topology.Algebra.Module.Compact
public import Theorem.NumberTheory.NumberField.AdeleLocallyCompact.Part2
public import Instance.T2Space.InfiniteAdeleRing
public import Instance.T2Space.FiniteAdeleRing
public import Instance.LocallyCompactSpace.FiniteAdeleRing
public import Instance.T2Space.AdeleRing
public import Instance.LocallyCompactSpace.AdeleRing
open scoped Valued Pointwise
open IsDedekindDomain NumberField Valued.integer IsDedekindDomain.HeightOneSpectrum
public section


/--
[finite_residueField](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/AdeleLocallyCompact.lean)
-/
@[path]
private lemma finite_residueField_eq
  [Field K] [NumberField K]
  {v : HeightOneSpectrum (𝓞 K)} :
-- imply
  Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
-- proof
  apply IsDedekindDomain.HeightOneSpectrum.finite_residueField K v

/--
[isCompact_adicCompletionIntegers](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/AdeleLocallyCompact.lean)
-/
@[path]
private lemma isCompact_adicCompletionIntegers_eq
  [Field K] [NumberField K]
  {v : HeightOneSpectrum (𝓞 K)} :
-- imply
  IsCompact (↑(v.adicCompletionIntegers K) : Set (v.adicCompletion K)) := by
-- proof
  apply IsDedekindDomain.HeightOneSpectrum.isCompact_adicCompletionIntegers K v


-- created on 2026-10-20
