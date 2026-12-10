module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.NumberField.NormalizedPlace
open NumberField


/--
[FinitePlace.normalizedAbsoluteValue_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/NormalizedPlace.lean)
-/
@[path]
private lemma main
  [Field K] [NumberField K]
  {v : FinitePlace K}
  {x : K} :
-- imply
  v.normalizedAbsoluteValue x = v x ^ (1 / (Module.finrank ℚ K : ℝ)) := by
-- proof
  rw [FinitePlace.normalizedAbsoluteValue, AbsoluteValue.rpow_apply, FinitePlace.coe_apply]

public alias NumberField.FinitePlace.normalizedAbsoluteValue_apply := main

/--
[FinitePlace.normalizedAbsoluteValue_apply_eq_adicAbv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/NormalizedPlace.lean)
-/
@[path]
private lemma normalizedAbsoluteValue_apply_eq_adicAbv
  [Field K] [NumberField K]
  {v : FinitePlace K}
  {x : K} :
-- imply
  v.normalizedAbsoluteValue x =
    (HeightOneSpectrum.adicAbv K v.maximalIdeal x) ^
    (1 / (Module.finrank ℚ K : ℝ)) := by
-- proof
  rw [NumberField.FinitePlace.normalizedAbsoluteValue_apply,
    ← FinitePlace.norm_embedding v.maximalIdeal x, FinitePlace.norm_embedding_eq]

public alias NumberField.FinitePlace.normalizedAbsoluteValue_apply_eq_adicAbv :=
  normalizedAbsoluteValue_apply_eq_adicAbv

/--
[InfinitePlace.normalizedAbsoluteValue_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/NormalizedPlace.lean)
-/
@[path]
private lemma normalizedAbsoluteValue_apply
  [Field K] [NumberField K]
  {v : InfinitePlace K}
  {x : K} :
-- imply
  v.normalizedAbsoluteValue x = v x ^ ((v.mult : ℝ) / (Module.finrank ℚ K : ℝ)) := by
-- proof
  rw [InfinitePlace.normalizedAbsoluteValue, AbsoluteValue.rpow_apply, InfinitePlace.coe_apply]

public alias NumberField.InfinitePlace.normalizedAbsoluteValue_apply :=
  normalizedAbsoluteValue_apply

/--
[InfinitePlace.normalizedAbsoluteValue_apply_of_isReal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/NormalizedPlace.lean)
-/
@[path]
private lemma normalizedAbsoluteValue_apply_of_isReal
  [Field K] [NumberField K]
  {v : InfinitePlace K}
  {x : K}
-- given
  (hv : v.IsReal) :
-- imply
  v.normalizedAbsoluteValue x = v x ^ (1 / (Module.finrank ℚ K : ℝ)) := by
-- proof
  rw [NumberField.InfinitePlace.normalizedAbsoluteValue_apply, hv.mult_eq_one]
  norm_num

public alias NumberField.InfinitePlace.normalizedAbsoluteValue_apply_of_isReal :=
  normalizedAbsoluteValue_apply_of_isReal

/--
[InfinitePlace.normalizedAbsoluteValue_apply_of_isComplex](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/NormalizedPlace.lean)
-/
@[path]
private lemma normalizedAbsoluteValue_apply_of_isComplex
  [Field K] [NumberField K]
  {v : InfinitePlace K}
  {x : K}
-- given
  (hv : v.IsComplex) :
-- imply
  v.normalizedAbsoluteValue x = v x ^ (2 / (Module.finrank ℚ K : ℝ)) := by
-- proof
  rw [NumberField.InfinitePlace.normalizedAbsoluteValue_apply, hv.mult_eq_two]
  norm_num

public alias NumberField.InfinitePlace.normalizedAbsoluteValue_apply_of_isComplex :=
  normalizedAbsoluteValue_apply_of_isComplex


-- created on 2026-10-20
-- updated on 2026-12-10
