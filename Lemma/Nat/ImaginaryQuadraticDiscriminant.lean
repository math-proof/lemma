module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.ImaginaryQuadraticDiscriminant.Part2
public import Notation.Algebra.Power
open ImaginaryQuadraticDiscriminant ImaginaryQuadraticDiscriminantDecomposition


/--
[isImaginaryQuadraticDiscriminant_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ImaginaryQuadraticDiscriminant.lean)
-/
@[path]
private lemma isImaginaryQuadraticDiscriminant_iff
  {D : ℤ} :
-- imply
  IsImaginaryQuadraticDiscriminant D ↔ D < 0 ∧ (D % 4 = 0 ∨ D % 4 = 1) :=
-- proof
  Iff.rfl

/--
[isFundamentalImaginaryQuadraticDiscriminant_isFundamentalDiscriminant](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ImaginaryQuadraticDiscriminant.lean)
-/
@[path]
private lemma isFundamentalImaginaryQuadraticDiscriminant_isFundamentalDiscriminant
  {D : ℤ}
-- given
  (h : IsFundamentalImaginaryQuadraticDiscriminant D) :
-- imply
  MetaMathlibExt.IsFundamentalDiscriminant D :=
-- proof
  h.2

/--
[isFundamentalImaginaryQuadraticDiscriminant_isImaginary](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ImaginaryQuadraticDiscriminant.lean)
-/
@[path]
private lemma isFundamentalImaginaryQuadraticDiscriminant_isImaginary
  {D : ℤ}
-- given
  (h : IsFundamentalImaginaryQuadraticDiscriminant D) :
-- imply
  IsImaginaryQuadraticDiscriminant D := by
-- proof
  obtain ⟨hneg, hfund⟩ := h
  unfold MetaMathlibExt.IsFundamentalDiscriminant at hfund
  obtain ⟨_, hmod1⟩ | ⟨m, hDm, _, _⟩ := hfund
  · exact ⟨hneg, Or.inr hmod1⟩
  ·
    refine ⟨hneg, Or.inl ?_⟩
    simp [hDm]

private lemma mem_imaginaryQuadraticDiscriminants
  {D : ℤ} :
-- imply
  D ∈ imaginaryQuadraticDiscriminants ↔ IsImaginaryQuadraticDiscriminant D :=
-- proof
  Iff.rfl

private lemma mem_fundamentalImaginaryQuadraticDiscriminants
  {D : ℤ} :
-- imply
  D ∈ fundamentalImaginaryQuadraticDiscriminants ↔
    IsFundamentalImaginaryQuadraticDiscriminant D :=
-- proof
  Iff.rfl

private lemma isImaginaryQuadraticDiscriminant_mk
  {D : ℤ}
-- given
  (hneg : D < 0)
  (hmod : D % 4 = 0 ∨ D % 4 = 1) :
-- imply
  IsImaginaryQuadraticDiscriminant D :=
-- proof
  ⟨hneg, hmod⟩

private lemma isImaginaryQuadraticDiscriminant_neg
  {D : ℤ}
-- given
  (h : IsImaginaryQuadraticDiscriminant D) :
-- imply
  D < 0 :=
-- proof
  h.1

private lemma isImaginaryQuadraticDiscriminant_mod
  {D : ℤ}
-- given
  (h : IsImaginaryQuadraticDiscriminant D) :
-- imply
  D % 4 = 0 ∨ D % 4 = 1 :=
-- proof
  h.2

private lemma isImaginaryQuadraticDiscriminant_of_mod_zero
  {D : ℤ}
-- given
  (hneg : D < 0)
  (hmod : D % 4 = 0) :
-- imply
  IsImaginaryQuadraticDiscriminant D :=
-- proof
  ⟨hneg, Or.inl hmod⟩

private lemma isImaginaryQuadraticDiscriminant_of_mod_one
  {D : ℤ}
-- given
  (hneg : D < 0)
  (hmod : D % 4 = 1) :
-- imply
  IsImaginaryQuadraticDiscriminant D :=
-- proof
  ⟨hneg, Or.inr hmod⟩

private lemma isFundamentalImaginaryQuadraticDiscriminant_iff
  {D : ℤ} :
-- imply
  IsFundamentalImaginaryQuadraticDiscriminant D ↔
    D < 0 ∧ MetaMathlibExt.IsFundamentalDiscriminant D :=
-- proof
  Iff.rfl

/--
[isFundamental](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ImaginaryQuadraticDiscriminant.lean)
-/
@[path]
private lemma isFundamental
  {D : ℤ}
-- given
  (h : ImaginaryQuadraticDiscriminantDecomposition D) :
-- imply
  IsFundamentalImaginaryQuadraticDiscriminant h.D_K :=
-- proof
  h.hD_K

/--
[u_ge_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ImaginaryQuadraticDiscriminant.lean)
-/
@[path]
private lemma u_ge_one
  {D : ℤ}
-- given
  (h : ImaginaryQuadraticDiscriminantDecomposition D) :
-- imply
  h.u ≥ 1 :=
-- proof
  h.hu

/--
[prop_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ImaginaryQuadraticDiscriminant.lean)
-/
@[path]
private lemma prop_eq
  {D : ℤ}
-- given
  (h : ImaginaryQuadraticDiscriminantDecomposition D) :
-- imply
  D = h.u² * h.D_K :=
-- proof
  h.hD

/--
[isFundamentalImaginaryQuadraticDiscriminant_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ImaginaryQuadraticDiscriminant.lean)
-/
@[path]
private lemma main
  {D : ℤ}
-- given
  (hneg : D < 0)
  (hfund : MetaMathlibExt.IsFundamentalDiscriminant D) :
-- imply
  IsFundamentalImaginaryQuadraticDiscriminant D :=
-- proof
  ⟨hneg, hfund⟩


-- created on 2026-10-20
-- updated on 2026-12-06
