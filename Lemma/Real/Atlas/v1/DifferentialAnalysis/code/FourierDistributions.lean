module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.DifferentialAnalysis.code.FourierDistributions
open MeasureTheory FourierDistributions
open scoped SchwartzMap FourierTransform
open TemperedDistribution LineDeriv
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[fourierDistrib_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {u : 𝓢'(V, ℂ)}
  {φ : 𝓢(V, ℂ)} :
-- imply
  (𝓕 u) φ = u (𝓕 φ) :=
-- proof
  rfl


/--
[fourierDistrib_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
public abbrev FourierDistributions.fourierDistrib_apply := @_root_.main


/--
[fourier_tempDistrib_isomorphism](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
@[path]
private lemma fourier_tempDistrib_isomorphism_path
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] :
-- imply
  ∃ e : 𝓢'(V, ℂ) ≃L[ℂ] 𝓢'(V, ℂ), (∀ u, e u = 𝓕 u) ∧ (∀ u, e.symm u = 𝓕⁻ u) :=
-- proof
  ⟨fourierTempDistribCLE,
    fun u => FourierTransform.fourierCLE_apply u,
    fun u => FourierTransform.fourierCLE_symm_apply u⟩


/--
[fourier_tempDistrib_isomorphism](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
public abbrev FourierDistributions.fourier_tempDistrib_isomorphism := @_root_.fourier_tempDistrib_isomorphism_path


/--
[fourierTempDistribCLE_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
@[path]
private lemma fourierTempDistribCLE_apply_path
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {u : 𝓢'(V, ℂ)} :
-- imply
  fourierTempDistribCLE u = 𝓕 u :=
-- proof
  FourierTransform.fourierCLE_apply u


/--
[fourierTempDistribCLE_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
public abbrev FourierDistributions.fourierTempDistribCLE_apply := @_root_.fourierTempDistribCLE_apply_path


/--
[fourierTempDistribCLE_symm_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
@[path]
private lemma fourierTempDistribCLE_symm_apply_path
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {u : 𝓢'(V, ℂ)} :
-- imply
  fourierTempDistribCLE.symm u = 𝓕⁻ u :=
-- proof
  FourierTransform.fourierCLE_symm_apply u
open TemperedDistribution LineDeriv


/--
[fourierTempDistribCLE_symm_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
public abbrev FourierDistributions.fourierTempDistribCLE_symm_apply := @_root_.fourierTempDistribCLE_symm_apply_path


/--
[fourier_lineDeriv_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
@[path]
private lemma fourier_lineDeriv_eq_path
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {u : 𝓢'(V, ℂ)}
  {m : V} :
-- imply
  𝓕 (∂_{m} u) = (2 * Real.pi * Complex.I) • smulLeftCLM ℂ (inner ℝ · m) (𝓕 u) :=
-- proof
  TemperedDistribution.fourier_lineDerivOp_eq u m


/--
[fourier_lineDeriv_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
public abbrev FourierDistributions.fourier_lineDeriv_eq := @_root_.fourier_lineDeriv_eq_path


/--
[lineDeriv_fourier_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
@[path]
private lemma lineDeriv_fourier_eq_path
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {u : 𝓢'(V, ℂ)}
  {m : V} :
-- imply
  ∂_{m} (𝓕 u) = 𝓕 (-(2 * Real.pi * Complex.I) • smulLeftCLM ℂ (inner ℝ · m) u) :=
-- proof
  TemperedDistribution.lineDerivOp_fourier_eq u m


/--
[lineDeriv_fourier_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
public abbrev FourierDistributions.lineDeriv_fourier_eq := @_root_.lineDeriv_fourier_eq_path


/--
[iteratedMulOp_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
@[path]
private lemma iteratedMulOp_zero_path
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {m : Fin 0 → V}
  {u : 𝓢'(V, ℂ)} :
-- imply
  iteratedMulOp m u = u :=
-- proof
  rfl


/--
[iteratedMulOp_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
public abbrev FourierDistributions.iteratedMulOp_zero := @_root_.iteratedMulOp_zero_path


/--
[fourier_iteratedLineDerivOp_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
@[path]
private lemma fourier_iteratedLineDerivOp_eq_path
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {u : 𝓢'(V, ℂ)}
  {n : ℕ}
  {m : Fin n → V} :
-- imply
  𝓕 (∂^{m} u) = (2 * Real.pi * Complex.I) ^ n • iteratedMulOp m (𝓕 u) := by
-- proof
  induction n with
  | zero => simp [iteratedLineDerivOp_fin_zero, iteratedMulOp]
  | succ n IH =>
    rw [iteratedLineDerivOp_succ_left, TemperedDistribution.fourier_lineDerivOp_eq,
      IH (Fin.tail m)]
    simp only [iteratedMulOp, map_smul, smul_smul, pow_succ]
    ring_nf


/--
[fourier_iteratedLineDerivOp_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
public abbrev FourierDistributions.fourier_iteratedLineDerivOp_eq := @_root_.fourier_iteratedLineDerivOp_eq_path


/--
[iteratedLineDerivOp_fourier_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
@[path]
private lemma iteratedLineDerivOp_fourier_eq_path
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {u : 𝓢'(V, ℂ)}
  {n : ℕ}
  {m : Fin n → V} :
-- imply
  ∂^{m} (𝓕 u) = 𝓕 ((-(2 * Real.pi * Complex.I)) ^ n • iteratedMulOp m u) := by
-- proof
  induction n with
  | zero => simp [iteratedLineDerivOp_fin_zero, iteratedMulOp]
  | succ n IH =>
    rw [iteratedLineDerivOp_succ_left, IH (Fin.tail m),
      TemperedDistribution.lineDerivOp_fourier_eq]
    simp only [iteratedMulOp, map_smul, smul_smul, pow_succ]
    ring_nf


/--
[iteratedLineDerivOp_fourier_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
public abbrev FourierDistributions.iteratedLineDerivOp_fourier_eq := @_root_.iteratedLineDerivOp_fourier_eq_path


/--
[fourier_tempDistrib_multiindex_exchange](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierDistributions.lean)
-/
@[path]
private lemma fourier_tempDistrib_multiindex_exchange_path
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] :
-- imply
  (∃ e : 𝓢'(V, ℂ) ≃L[ℂ] 𝓢'(V, ℂ), (∀ u, e u = 𝓕 u) ∧ (∀ u, e.symm u = 𝓕⁻ u)) ∧ (∀ (u : 𝓢'(V, ℂ)) {n : ℕ} (m : Fin n → V), 𝓕 (∂^{m} u) = (2 * Real.pi * Complex.I) ^ n • iteratedMulOp m (𝓕 u)) ∧ (∀ (u : 𝓢'(V, ℂ)) {n : ℕ} (m : Fin n → V), ∂^{m} (𝓕 u) = 𝓕 ((-(2 * Real.pi * Complex.I)) ^ n • iteratedMulOp m u)) :=
-- proof
  ⟨fourier_tempDistrib_isomorphism_path, fourier_iteratedLineDerivOp_eq_path,
    iteratedLineDerivOp_fourier_eq_path⟩


-- created on 2026-10-23
-- updated on 2026-12-30