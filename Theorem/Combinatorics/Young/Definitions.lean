module
public import Mathlib
public import Def.GroupTheory.Perm.Basics.Part4
public import Instance.Decidable.IsInvolution
public import Lemma.PowerSeries.CommutativeRings
public import Notation.Combinatorics.Young.Definitions
open scoped Polynomial
open MvPolynomial Finset


public section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/
/-!
# Definitions and Examples of Symmetric Polynomials

This file formalizes the definitions and basic properties of symmetric polynomials,
following Section "Definitions and examples of symmetric polynomials" (sec.sf.sp) of the source.

## Main definitions

* We use Mathlib's `MvPolynomial.IsSymmetric` for the notion of symmetric polynomials.
* `MvPolynomial.symmetricSubalgebra σ R` is the ring of symmetric polynomials.
* `MvPolynomial.esymm σ R n` is the n-th elementary symmetric polynomial.
* `MvPolynomial.hsymm σ R n` is the n-th complete homogeneous symmetric polynomial.
* `MvPolynomial.psum σ R n` is the n-th power sum.

## Main results

* The symmetric group acts on polynomials by permuting variables (Proposition prop.sf.SN-acts)
* The action is by K-algebra automorphisms (Proposition prop.sf.SN-acts-by-alg-auts)
* The set of symmetric polynomials forms a K-subalgebra (Theorem thm.sf.S-subalg)
* For n > N, the n-th elementary symmetric polynomial is zero (Proposition prop.sf.en=0)
* Newton-Girard formulas relating e_n, h_n, and p_n (Theorem thm.sf.NG)
* Fundamental Theorem of Symmetric Polynomials (Theorem thm.sf.ftsf)
* A polynomial is symmetric iff it is invariant under simple transpositions (Lemma lem.sf.simples-enough)

## References

* Source: SymmetricFunctions/Definitions.tex, sec.sf.sp

## Implementation notes

Mathlib already provides extensive support for symmetric polynomials via `MvPolynomial.IsSymmetric`
and related definitions. This file connects the textbook presentation to Mathlib's API
and provides additional lemmas following the source material.

The symmetric group action on polynomials is given by `MvPolynomial.rename` in Mathlib.
For a permutation σ : Equiv.Perm (Fin N), the action σ · f is `MvPolynomial.rename σ f`.
-/
/-! Compatibility with the pre-2026 `MvPolynomial.coeff m p` argument order. -/
namespace AlgebraicCombinatorics

namespace SymmetricPolynomials

variable {K : Type*} [CommRing K]

variable {N : ℕ}

variable {σ : Type*}

/-!
## Proposition prop.sf.SN-acts: The action is a well-defined group action

(a) id · f = f for every f ∈ P
(b) (στ) · f = σ · (τ · f) for every σ, τ ∈ S_N and f ∈ P
-/


/-- The identity permutation acts trivially (Proposition prop.sf.SN-acts (a)).
    Label: prop.sf.SN-acts -/
theorem permAction_id (f : P K N) : (1 : Equiv.Perm (Fin N)) •ₚ f = f := by
  simp only [permAction, Equiv.Perm.coe_one, rename_id]
  rfl

/-- Composition of permutation actions (Proposition prop.sf.SN-acts (b)).
    Label: prop.sf.SN-acts -/
theorem permAction_mul (σ τ : Equiv.Perm (Fin N)) (f : P K N) :
    (σ * τ) •ₚ f = σ •ₚ (τ •ₚ f) := by
  simp only [permAction, rename_rename]
  rfl

end SymmetricPolynomials
end AlgebraicCombinatorics
