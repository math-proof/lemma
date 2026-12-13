module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Theorem.Algebra.Polynomial.RealRooted.Part2
open scoped ComplexOrder Matrix.Norms.L2Operator


public abbrev Matrix.ksL2_opNorm_eq_norm_eigenvalues
  {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
-- given
  (hA : A.IsHermitian) :
-- imply
  ‖A‖ = ‖fun i ↦ (hA.eigenvalues i : ℂ)‖ := by
-- proof
  calc
    _ = ‖(((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ)) hA.eigenvectorUnitary)
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)))‖ :=
      congrArg norm hA.spectral_theorem
    _ = ‖fun i ↦ (hA.eigenvalues i : ℂ)‖ := by
      rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
        CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
        Matrix.l2_opNorm_diagonal]
      rfl

public abbrev Matrix.IsHermitian.charpoly_isRealRooted
  [Fintype n] [DecidableEq n]
  {A : Matrix n n ℂ}
-- given
  (hA : A.IsHermitian) :
-- imply
  A.charpoly.IsRealRooted := by
-- proof
  intro z hz
  rw [hA.roots_charpoly_eq_eigenvalues] at hz
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hz
  simp

public abbrev Matrix.PosSemidef.l2_opNorm_eq_maxRealRoot_charpoly
  [Fintype n] [DecidableEq n] [Nonempty n]
  {A : Matrix n n ℂ}
-- given
  (hA : A.PosSemidef) :
-- imply
  ‖A‖ = A.charpoly.maxRealRoot := by
-- proof
  rw [Matrix.ksL2_opNorm_eq_norm_eigenvalues hA.1]
  have heigen_root (i : n) : (hA.1.eigenvalues i : ℂ) ∈ A.charpoly.roots := by
    rw [hA.1.roots_charpoly_eq_eigenvalues]
    apply Multiset.mem_map.mpr
    exact ⟨i, by simp, rfl⟩
  have heigen_le (i : n) : hA.1.eigenvalues i ≤ A.charpoly.maxRealRoot :=
    A.charpoly.root_re_le_maxRealRoot (heigen_root i)
  let i₀ : n := Classical.choice inferInstance
  have hmax_nonneg : 0 ≤ A.charpoly.maxRealRoot :=
    (hA.eigenvalues_nonneg i₀).trans (heigen_le i₀)
  apply le_antisymm
  ·
    apply (pi_norm_le_iff_of_nonneg hmax_nonneg).mpr
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA.eigenvalues_nonneg i)]
    exact heigen_le i
  ·
    have hdegree : 0 < A.charpoly.natDegree := by
      simpa only [Matrix.charpoly_natDegree_eq_dim] using
        (Fintype.card_pos : 0 < Fintype.card n)
    have hroot : (A.charpoly.maxRealRoot : ℂ) ∈ A.charpoly.roots :=
      A.charpoly.coe_maxRealRoot_mem_roots hA.1.charpoly_isRealRooted hdegree
    rw [hA.1.roots_charpoly_eq_eigenvalues] at hroot
    obtain ⟨i, hi, heq⟩ := Multiset.mem_map.mp hroot
    have hmax_eq : A.charpoly.maxRealRoot = hA.1.eigenvalues i := by
      have hre := congrArg Complex.re heq
      simpa using hre.symm
    rw [hmax_eq]
    calc
      _ = ‖(hA.1.eigenvalues i : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA.eigenvalues_nonneg i)]
      _ ≤ ‖fun j ↦ (hA.1.eigenvalues j : ℂ)‖ :=
        norm_le_pi_norm (fun j ↦ (hA.1.eigenvalues j : ℂ)) i


/--
[ksL2_opNorm_eq_norm_eigenvalues](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Matrix/Spectrum.lean)
-/
@[path]
private lemma main
  [Fintype n] [DecidableEq n]
  {A : Matrix n n ℂ}
-- given
  (h : A.IsHermitian) :
-- imply
  ‖A‖ = ‖fun i ↦ (h.eigenvalues i : ℂ)‖ :=
-- proof
  Matrix.ksL2_opNorm_eq_norm_eigenvalues h

/--
[IsHermitian.charpoly_isRealRooted](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Matrix/Spectrum.lean)
-/
@[path]
private lemma charpoly_isRealRooted
  [Fintype n] [DecidableEq n]
  {A : Matrix n n ℂ}
-- given
  (h : A.IsHermitian) :
-- imply
  A.charpoly.IsRealRooted :=
-- proof
  Matrix.IsHermitian.charpoly_isRealRooted h

/--
[PosSemidef.l2_opNorm_eq_maxRealRoot_charpoly](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Matrix/Spectrum.lean)
-/
@[path]
private lemma l2_opNorm_eq_maxRealRoot_charpoly
  [Fintype n] [DecidableEq n] [Nonempty n]
  {A : Matrix n n ℂ}
-- given
  (h : A.PosSemidef) :
-- imply
  ‖A‖ = A.charpoly.maxRealRoot :=
-- proof
  Matrix.PosSemidef.l2_opNorm_eq_maxRealRoot_charpoly h


-- created on 2026-10-20
-- updated on 2026-12-13
