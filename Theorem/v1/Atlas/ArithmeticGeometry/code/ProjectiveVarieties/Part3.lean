module
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Def.v1.Atlas.ArithmeticGeometry.code.ProjectiveVarieties.Part5
open scoped LinearAlgebra.Projectivization


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/ProjectiveVarieties.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open MvPolynomial Finsupp

open scoped LinearAlgebra.Projectivization

namespace Theorem1323

variable {n : ℕ}

lemma homogenize_mem_homogenizeIdeal {k : Type*} [Field k]
    {I : Ideal (MvPolynomial (Fin n) k)} {f : MvPolynomial (Fin n) k} (hf : f ∈ I) :
    ProjectiveClosure.homogenize f ∈ ProjectiveClosure.homogenizeIdeal I :=
  Ideal.subset_span ⟨f, hf, rfl⟩

lemma eval_single_homogenized_monomial {k : Type*} [Field k]
    (m : Fin n →₀ ℕ) (c : k) (d : ℕ) (P : Fin n → k) :
    eval ((0 : Fin (n + 1)).insertNth (1 : k) P)
      (monomial (m.mapDomain Fin.succ + Finsupp.single 0 (d - m.sum fun _ e => e)) c) =
        c * m.prod (fun i e => P i ^ e) := by
  rw [eval_monomial, prod_add_index (by simp) (by intros; rw [pow_add]),
    prod_mapDomain_index (by simp) (by intros; rw [pow_add]),
    prod_single_index (by simp)]
  simp [Fin.insertNth_apply_same, one_pow]

lemma eval_homogenize_at_one_cons {k : Type*} [Field k]
    (f : MvPolynomial (Fin n) k) (P : Fin n → k) :
    eval ((0 : Fin (n + 1)).insertNth (1 : k) P) (ProjectiveClosure.homogenize f) =
      eval P f := by
  simp only [ProjectiveClosure.homogenize, map_sum]
  conv_rhs => rw [f.as_sum, map_sum]
  congr 1; ext m
  rw [eval_single_homogenized_monomial, eval_monomial]

lemma eval_comp_dehomogenize_eq (k : Type*) [Field k] (P : Fin n → k) :
    (eval P).comp (AffineParts.dehomogenize k (0 : Fin (n + 1))) =
      eval ((0 : Fin (n + 1)).insertNth (1 : k) P) := by
  apply ringHom_ext
  · intro a; simp [AffineParts.dehomogenize]
  · intro j
    simp only [RingHom.comp_apply, AffineParts.dehomogenize, eval₂Hom_X']
    by_cases hj : j = (0 : Fin (n + 1))
    · subst hj; simp [Fin.insertNth_apply_same]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj; simp

lemma eval_dehomogenize_eq (k : Type*) [Field k]
    (g : MvPolynomial (Fin (n + 1)) k) (P : Fin n → k) :
    eval P (AffineParts.dehomogenize k (0 : Fin (n + 1)) g) =
      eval ((0 : Fin (n + 1)).insertNth (1 : k) P) g := by
  rw [← RingHom.comp_apply, eval_comp_dehomogenize_eq]

lemma eval_homogenize_dehomogenize_eq (k : Type*) [Field k]
    (f : MvPolynomial (Fin (n + 1)) k) (P : Fin n → k) :
    eval ((0 : Fin (n + 1)).insertNth (1 : k) P)
        (ProjectiveClosure.homogenize (AffineParts.dehomogenize k 0 f)) =
      eval ((0 : Fin (n + 1)).insertNth (1 : k) P) f := by
  rw [eval_homogenize_at_one_cons, eval_dehomogenize_eq]

lemma homogenize_dehomogenize_mem_homogenizeIdeal (k : Type*) [Field k]
    {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {f : MvPolynomial (Fin (n + 1)) k}
    (hf : f ∈ I) :
    ProjectiveClosure.homogenize (AffineParts.dehomogenize k 0 f) ∈
      ProjectiveClosure.homogenizeIdeal (I.map (AffineParts.dehomogenize k 0)) :=
  homogenize_mem_homogenizeIdeal (Ideal.mem_map_of_mem _ hf)

lemma projective_closure_cap_affine_eq (k : Type*) [Field k]
    (I : Ideal (MvPolynomial (Fin n) k)) :
    {P : Fin n → k | ∀ g ∈ ProjectiveClosure.homogenizeIdeal I,
      eval ((0 : Fin (n + 1)).insertNth (1 : k) P) g = 0} =
    {P : Fin n → k | ∀ f ∈ I, eval P f = 0} := by
  ext P
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hP f hf
    rw [← eval_homogenize_at_one_cons]
    exact hP _ (homogenize_mem_homogenizeIdeal hf)
  · intro hP g hg
    have hgen : ∀ s ∈ ProjectiveClosure.homogenizeSet I,
      eval ((0 : Fin (n + 1)).insertNth (1 : k) P) s = 0 := by
      rintro _ ⟨f, hf, rfl⟩
      rw [eval_homogenize_at_one_cons]
      exact hP f hf
    have hker : ProjectiveClosure.homogenizeIdeal I ≤
      RingHom.ker (eval ((0 : Fin (n + 1)).insertNth (1 : k) P)) := by
      rw [ProjectiveClosure.homogenizeIdeal]
      exact Ideal.span_le.mpr fun s hs => hgen s hs
    exact hker hg

end Theorem1323

namespace Theorem1324

variable {n : ℕ} (k : Type*) [Field k]


/-- Theorem 13.24. For any ideal $I \subseteq k[X_0, \ldots, X_n]$, the affine
piece $\{P \mid f(1, P) = 0 \,\forall f \in I\}$ equals the affine piece of
the projective closure of $I$ dehomogenized at $X_0$ and re-homogenized. -/
theorem projective_closure_of_affinePart_eq
    (I : Ideal (MvPolynomial (Fin (n + 1)) k)) :
    {P : Fin n → k | ∀ f ∈ I,
      eval ((0 : Fin (n + 1)).insertNth (1 : k) P) f = 0} =
    {P : Fin n → k | ∀ g ∈ ProjectiveClosure.homogenizeIdeal
        (I.map (AffineParts.dehomogenize k 0)),
      eval ((0 : Fin (n + 1)).insertNth (1 : k) P) g = 0} := by
  ext P
  simp only [Set.mem_setOf_eq]
  constructor
  ·


    intro hP g hg

    have h13_23 := Theorem1323.projective_closure_cap_affine_eq k
      (I.map (AffineParts.dehomogenize k 0))
    have hP_affine : P ∈ {P : Fin n → k |
        ∀ f ∈ I.map (AffineParts.dehomogenize k 0), eval P f = 0} := by
      intro h hh

      have : I.map (AffineParts.dehomogenize k 0) ≤ RingHom.ker (eval P) := by
        rw [Ideal.map_le_iff_le_comap]
        intro f hf
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        rw [Theorem1323.eval_dehomogenize_eq]
        exact hP f hf
      exact this hh
    exact (h13_23 ▸ hP_affine) g hg
  ·


    intro hP f hf
    rw [← Theorem1323.eval_homogenize_dehomogenize_eq k f P]
    exact hP _ (Theorem1323.homogenize_dehomogenize_mem_homogenizeIdeal k hf)

end Theorem1324

end

noncomputable section

set_option synthInstance.maxHeartbeats 80000

open MvPolynomial Finsupp

open scoped LinearAlgebra.Projectivization

namespace Corollary1326

variable {n : ℕ} (k : Type*) [Field k]

/-- Functoriality: equal subsets have equal vanishing ideals. -/
lemma vanishingIdeal_eq_of_set_eq (S T : Set (Fin n → k)) (h : S = T) :
    vanishingIdeal k S = vanishingIdeal k T :=
  congrArg (vanishingIdeal k) h

end Corollary1326
end
