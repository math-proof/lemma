import Mathlib
import Initialize.Tactic.Attr.Basic
open scoped TensorProduct
open MvPolynomial


private lemma mem_span_range_X_iff {σ : Type*} {R : Type*} [CommRing R] (p : MvPolynomial σ R) :
  p ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ↔ constantCoeff p = 0 := by
  classical
  rw [← Set.image_univ, mem_ideal_span_X_image, constantCoeff_eq]
  constructor
  ·
    intro h
    by_contra hne
    have h0 : (0 : σ →₀ ℕ) ∈ p.support := by rwa [mem_support_iff]
    obtain ⟨i, -, hi⟩ := h 0 h0
    exact hi rfl
  ·
    intro h mono hm
    by_contra hall
    push Not at hall
    have : mono = 0 := Finsupp.ext fun i => hall i (Set.mem_univ i)
    subst this
    rw [mem_support_iff] at hm
    exact hm h

private lemma aux : ∀ (m : ℕ) (B : Type u) [CommRing B] (c : Fin m → MvPolynomial (Fin m) B),
    ∑ j, c j * X j = 0 →
    ∃ e : Fin m → Fin m → MvPolynomial (Fin m) B,
      (∀ j k, e j k = -e k j) ∧ (∀ j, e j j = 0) ∧ ∀ j, c j = ∑ k, e j k * X k := by
  intro m
  induction m with
  | zero =>
    intro B _ c _
    exact ⟨fun _ _ => 0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro B _ c h₀
    classical
    let ψ : MvPolynomial (Fin (n + 1)) B ≃ₐ[B] MvPolynomial (Fin n) (Polynomial B) :=
      (renameEquiv B (_root_.finSuccEquiv n)).trans (optionEquivRight B (Fin n))
    have hψ0 : ψ (X 0) = C Polynomial.X := by
      simp [ψ, renameEquiv, rename_X, finSuccEquiv_zero]
    have hψs : ∀ i : Fin n, ψ (X i.succ) = X i := by
      intro i
      simp [ψ, renameEquiv, rename_X, finSuccEquiv_succ]
    have hrel : ψ (c 0) * C Polynomial.X + ∑ i : Fin n, ψ (c i.succ) * X i = 0 := by
      have h := congrArg ψ h₀
      rw [map_sum, Fin.sum_univ_succ, map_zero, map_mul, hψ0] at h
      simpa only [map_mul, hψs] using h
    have hmem : ψ (c 0) ∈ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) (Polynomial B))) := by
      have h1 : ψ (c 0) * C Polynomial.X ∈ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) (Polynomial B))) := by
        rw [eq_neg_of_add_eq_zero_left hrel]
        exact Submodule.neg_mem _ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      rw [mem_span_range_X_iff] at h1 ⊢
      rw [map_mul, constantCoeff_C] at h1
      refine Polynomial.isRegular_X.right ?_
      show constantCoeff (ψ (c 0)) * Polynomial.X = 0 * Polynomial.X
      rw [h1, zero_mul]
    obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
    have hc' : ∑ i, (ψ (c i.succ) + u i * C Polynomial.X) * X i = 0 := by
      have hsum : ∑ i, u i * C Polynomial.X * X i = ψ (c 0) * C Polynomial.X := by
        rw [← hu, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      simp only [add_mul, Finset.sum_add_distrib, hsum]
      rwa [add_comm]
    obtain ⟨e', hskew', hdiag', he'⟩ := ih (Polynomial B) (fun i => ψ (c i.succ) + u i * C Polynomial.X) hc'
    let E : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) B := fun j k =>
      Fin.cases (Fin.cases 0 (fun k' => ψ.symm (u k')) k)
        (fun j' => Fin.cases (-ψ.symm (u j')) (fun k' => ψ.symm (e' j' k')) k) j
    have hE00 : E 0 0 = 0 := rfl
    have hE0s : ∀ k', E 0 (Fin.succ k') = ψ.symm (u k') := fun _ => rfl
    have hEs0 : ∀ j', E (Fin.succ j') 0 = -ψ.symm (u j') := fun _ => rfl
    have hEss : ∀ j' k', E (Fin.succ j') (Fin.succ k') = ψ.symm (e' j' k') := fun _ _ => rfl
    refine ⟨E, ?_, ?_, ?_⟩
    ·
      intro j k
      refine Fin.cases ?_ (fun j' => ?_) j <;> refine Fin.cases ?_ (fun k' => ?_) k
      · rw [hE00, neg_zero]
      · rw [hE0s, hEs0, neg_neg]
      · rw [hEs0, hE0s]
      · rw [hEss, hEss, hskew' j' k', map_neg]
    ·
      intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · exact hE00
      · rw [hEss, hdiag' j', map_zero]
    ·
      intro j
      apply ψ.injective
      rw [map_sum, Fin.sum_univ_succ, map_mul, hψ0]
      simp only [map_mul, hψs]
      refine Fin.cases ?_ (fun j' => ?_) j
      ·
        rw [hE00, map_zero, zero_mul, zero_add]
        simp only [hE0s, AlgEquiv.apply_symm_apply]
        exact hu.symm
      ·
        rw [hEs0, map_neg, AlgEquiv.apply_symm_apply]
        simp only [hEss, AlgEquiv.apply_symm_apply]
        rw [← he' j']
        ring

private lemma helper_main (B : Type*) [CommRing B] {m : ℕ} (c : Fin m → MvPolynomial (Fin m) B)
  (h₀ : ∑ j, c j * MvPolynomial.X j = 0) :
  ∃ e : Fin m → Fin m → MvPolynomial (Fin m) B,
    (∀ j k, e j k = -e k j) ∧ (∀ j, e j j = 0) ∧ ∀ j, c j = ∑ k, e j k * MvPolynomial.X k :=
  aux m B c h₀
/--
[MvPolynomial_exists_skew_eq_sum_mul_X_of_sum_mul_X_eq_zero](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_MvPolynomial_exists_skew_eq_sum_mul_X_of_sum_mul_X_eq_zero.lean)
-/
@[path]
private lemma main
  [CommRing B]
  {m : ℕ}
  {c : Fin m → MvPolynomial (Fin m) B}
-- given
  (h₀ : ∑ j, c j * MvPolynomial.X j = 0) :
-- imply
  ∃ e : Fin m → Fin m → MvPolynomial (Fin m) B,
      (∀ j k, e j k = -e k j) ∧ (∀ j, e j j = 0) ∧ ∀ j, c j = ∑ k, e j k * MvPolynomial.X k :=
-- proof
  helper_main B c h₀


-- created on 2026-10-23
-- updated on 2026-12-31
