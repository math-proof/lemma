module
public import Mathlib
public import Def.LinearAlgebra.Matrix.Determinant.LGV2.Part29
public import Def.Combinatorics.Young.OmegaInvolution.Part2
public import Def.Combinatorics.Enumerative.Partition.NPartition.Part9
public import Def.Combinatorics.Young.LittlewoodRichardson.Part17
public import Lemma.Matrix.LGV2
public import Lemma.Nat.NPartition
public import Instance.Decidable.IsRowWeakFilling
public import Instance.Decidable.IsColStrictFilling
public import Instance.Decidable.IsSSYTFillingNonSkew
open Finset BigOperators Matrix MvPolynomial


@[expose] public section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/
/-!
# The Pieri Rules and Jacobi-Trudi Identities

This file formalizes the Pieri rules for multiplying Schur polynomials by complete
homogeneous or elementary symmetric polynomials, and the Jacobi-Trudi identities
expressing skew Schur polynomials as determinants.

## Main definitions

* `NPartition`: An N-partition is a weakly decreasing N-tuple of nonnegative integers
* `NPartition.IsTranspose`: Predicate asserting that two partitions are transposes
* `SkewPartition`: A skew partition λ/μ is a pair of partitions with μ ⊆ λ
* `SkewPartition.isHorizontalStrip`: A skew partition is a horizontal strip if no two
  boxes in Y(λ/μ) lie in the same column
* `SkewPartition.isVerticalStrip`: A skew partition is a vertical strip if no two
  boxes in Y(λ/μ) lie in the same row
* `SkewPartition.isHorizontalNStrip`: A horizontal n-strip has exactly n boxes
* `SkewPartition.isVerticalNStrip`: A vertical n-strip has exactly n boxes
* `isHorizontalStripFun`: Canonical unbundled horizontal strip predicate with `(lam, mu)` order
* `isVerticalStripFun`: Canonical unbundled vertical strip predicate with `(lam, mu)` order
* `SSYT`: A semistandard Young tableau of shape λ
* `SkewSSYT`: A semistandard Young tableau of skew shape λ/μ
* `LatticePath`: A lattice path in ℤ² using north and east steps
* `Nipat`: A non-intersecting path tuple (for LGV lemma connection)

## Main results

* `pieri_horizontal`: h_n · s_μ = ∑_{λ/μ is horizontal n-strip} s_λ (Theorem thm.sf.pieri(a))
* `pieri_vertical`: e_n · s_μ = ∑_{λ/μ is vertical n-strip} s_λ (Theorem thm.sf.pieri(b))
* `horizontalStrip_iff_entries`: Characterization of horizontal strips via partition entries
    (Proposition prop.sf.strips.entries(a))
* `verticalStrip_iff_entries`: Characterization of vertical strips via partition entries
    (Proposition prop.sf.strips.entries(b))
* `jacobiTrudi_h`: s_{λ/μ} = det(h_{λᵢ - μⱼ - i + j}) (Theorem thm.sf.jt-h)
* `jacobiTrudi_e`: s_{λ/μ} = det(e_{λᵢᵗ - μⱼᵗ - i + j}) (Theorem thm.sf.jt-e)

## References

* Source: AlgebraicCombinatorics/tex/SymmetricFunctions/PieriJacobiTrudi.tex
* [Stanley, *Enumerative Combinatorics, Vol. 2*][Stanley-EC2]
* [Grinberg-Reiner, *Hopf algebras in combinatorics*][GriRei]

## Implementation notes

We work with N-partitions as length-N lists of weakly decreasing nonnegative integers.
Schur polynomials are defined via semistandard Young tableaux (SSYT).
The Jacobi-Trudi identities are proved using the Lindström-Gessel-Viennot lemma
(see AlgebraicCombinatorics/Determinants/LGV2.lean).

For h_n and e_n with negative n, we use the convention h_n = 0 and e_n = 0.

Note: In the source, M is the length of the partition tuples (for Jacobi-Trudi),
while N is the number of variables (entries in tableaux come from [N]).
We use a single parameter N for simplicity in this formalization.

### Strip Definition Conventions

There are three representations for horizontal/vertical strip predicates:

1. **Bundled (`SkewPartition.isHorizontalStrip`)**: Takes a `SkewPartition N` directly.
   Use when working with bundled skew partitions.

2. **Unbundled canonical (`isHorizontalStripFun`)**: Takes `(lam mu : Fin N → ℕ)` with
   argument order matching the mathematical notation λ/μ. **Preferred for new code.**

See `SkewPartition.isHorizontalStrip_iff_isHorizontalStripFun` for the equivalence lemma.
-/
namespace SymmetricFunctions

variable {N : ℕ} {R : Type*} [CommRing R]

/-- Finset of valid fillings for non-skew shapes. -/
noncomputable def ssytFillingFinsetNonSkew (lam : NPartition N) : Finset (Filling lam) :=
  Finset.univ.filter (isSSYTFillingNonSkew lam)

/-- Convert a valid filling to an SSYT. -/
def fillingToSSYT (lam : NPartition N) (f : Filling lam)
    (hf : isSSYTFillingNonSkew lam f) : SSYT lam where
  entries := f
  rowWeak := hf.1
  colStrict := hf.2

/-- The set of all SSYT of shape λ.
    This is finite because it's a subset of all fillings, which is finite. -/
noncomputable def ssytFinset (lam : NPartition N) : Finset (SSYT lam) :=
  (ssytFillingFinsetNonSkew lam).attach.map ⟨
    fun ⟨f, hf⟩ => fillingToSSYT lam f (Finset.mem_filter.mp hf).2,
    fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h => by
      simp only [Subtype.mk.injEq]
      have : (fillingToSSYT lam f₁ (Finset.mem_filter.mp hf₁).2).entries =
             (fillingToSSYT lam f₂ (Finset.mem_filter.mp hf₂).2).entries := by
        simp only [fillingToSSYT] at h
        cases h
        rfl
      exact this
  ⟩

/-- The set of all skew SSYT of shape λ/μ.
    This is finite because it's a subset of all fillings, which is finite. -/
noncomputable def skewSSYTFinset (s : SkewPartition N) : Finset (SkewSSYT s) :=
  -- We construct this by mapping from the finite set of valid fillings
  -- The noncomputable is needed because we need to construct SkewSSYT from fillings
  (ssytFillingFinset s).attach.map ⟨
    fun ⟨f, hf⟩ => fillingToSkewSSYT f (Finset.mem_filter.mp hf).2,
    fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h => by
      simp only [Subtype.mk.injEq]
      have : (fillingToSkewSSYT f₁ (Finset.mem_filter.mp hf₁).2).entries =
             (fillingToSkewSSYT f₂ (Finset.mem_filter.mp hf₂).2).entries := by
        simp only [fillingToSkewSSYT] at h
        cases h
        rfl
      exact this
  ⟩

end SymmetricFunctions
