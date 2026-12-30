module
import all Def.RingTheory.GradedAlgebra.MultigradedHilbertSyzygy
import all Def.RingTheory.GradedAlgebra.MultigradedHilbertSyzygy.Part3
public import Structure.RingTheory.GradedAlgebra.MultigradedFreeResolution
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Lemma.Int.GradedAlgebra.FiniteHomogeneousGenerators
public import Def.RingTheory.Polynomial.HilbertSyzygy
public import Theorem.Int.Polynomial.HilbertSyzygy
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Instance.RingTheory.GradedAlgebra.MultigradedHilbertSyzygy


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/GradedAlgebra/MultigradedHilbertSyzygy.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# Finite multigraded free resolutions over polynomial rings

Existence of a finite multigraded free resolution with finite homogeneous
basis types for every finitely generated module carrying the campaign
multigrading over `MvPolynomial (Fin n) K`.

Direct source for the existence claim: Hoffman–Wang,
*Regularity and Resolutions for Multigraded Modules*,
https://export.arxiv.org/e-print/math/0601101v1 lines 592-612, which states
that any finitely generated multigraded module has a finite free graded
resolution by finite direct sums of shifted copies of the polynomial algebra.

Motivation and multigraded Betti / Poincaré-series context: Braun–Davis,
*Antichain Simplices*, Journal of Integer Sequences 23 (2020),
https://cs.uwaterloo.ca/journals/JIS/VOL23/Braun/braun4.tex lines 856-876,
which records the Hilbert Syzygy consequence that the Poincaré series is a
polynomial over a polynomial ring. That JIS passage motivates this edge but
is not its proof source.

This edge claims finite termination only: no numerical bound `≤ n`, no
minimality or uniqueness, no base change, and no Poincaré-series conclusion.
-/
namespace MetaMathlibExt

universe u

open CategoryTheory MvPolynomial

noncomputable section

section mgsyz_FreeDecomposition

variable (K : Type u) [Field K] {n : ℕ} {ι : Type u}

theorem mgsyz_freeComponent_iSupIndep (δ : ι → Fin n →₀ ℤ) :
    iSupIndep (mgsyz_freeComponent K δ) := by
  rw [iSupIndep_def]
  intro α
  have hle : (⨆ β, ⨆ (_ : β ≠ α), mgsyz_freeComponent K δ β) ≤
      mgsyz_freeComplement K δ α := by
    apply iSup_le
    intro β
    apply iSup_le
    intro hβα f hf j a ha
    exact fun hα => hβα ((hf j a ha).symm.trans hα)
  refine Disjoint.mono_right hle ?_
  rw [Submodule.disjoint_def]
  intro f hf hfc
  apply Finsupp.ext
  intro j
  apply MvPolynomial.ext
  intro a
  by_contra ha
  have has : a ∈ (f j).support := MvPolynomial.mem_support_iff.mpr ha
  exact (hfc j a has) (hf j a has)

theorem mgsyz_freeComponent_iSup_eq_top (δ : ι → Fin n →₀ ℤ) :
    (⨆ β, mgsyz_freeComponent K δ β) = ⊤ := by
  apply eq_top_iff.mpr
  intro f hf
  rw [mgsyz_sum_freeProj K δ f]
  apply Submodule.sum_mem
  intro β hβ
  exact Submodule.mem_iSup_of_mem β (mgsyz_freeProj_mem K δ β f)

end mgsyz_FreeDecomposition
end
end MetaMathlibExt
