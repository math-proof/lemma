module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.FermatsLastTheorem.Part3
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.FermatsLastTheorem
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Def.v1.Atlas.EllipticCurves.code.ModularForms.Part7
public import Abbrev.ModularForm.Type.Int.SubgroupSL
public section
open Asymptotics Filter LinearMap IsSymmetric Module.End


namespace HeckeOperatorProperties

/--
[scaleLattice_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularForms.lean)
-/
theorem scaleLattice_comp
  {l mu : ℂˣ} :
-- imply
  scaleLattice l ∘ scaleLattice mu = scaleLattice (l * mu) := by
-- proof
  funext L
  simp only [Function.comp, scaleLattice]
  ext <;> simp [Units.val_mul, mul_assoc]


/--
[homothety_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularForms.lean)
-/
theorem homothety_mul
  {l mu : ℂˣ} :
-- imply
  homothetyR l * homothetyR mu = homothetyR (l * mu) := by
-- proof
  ext x
  show (FreeAbelianGroup.map (scaleLattice l)) ((FreeAbelianGroup.map (scaleLattice mu)) x) =
    (FreeAbelianGroup.map (scaleLattice (l * mu))) x
  rw [← FreeAbelianGroup.map_comp_apply, scaleLattice_comp]

end HeckeOperatorProperties

namespace NewformDefinition

/--
[DirichletSeries.eval_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularForms.lean)
-/
theorem DirichletSeries.eval_eq
  {L : DirichletSeries}
  {s : ℂ} :
-- imply
  L.eval s = LSeries L.coeffs s :=
-- proof
  rfl


/--
[DirichletSeries.summable_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularForms.lean)
-/
theorem DirichletSeries.summable_iff
  {L : DirichletSeries}
  {s : ℂ} :
-- imply
  L.summable s ↔ LSeriesSummable L.coeffs s :=
-- proof
  Iff.rfl


/--
[DirichletSeries.summable_of_isBigO_rpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularForms.lean)
-/
theorem DirichletSeries.summable_of_isBigO_rpow
  {L : DirichletSeries}
  {σ : ℝ}
  {s : ℂ}
-- given
  (hs : σ + 1 < s.re)
  (hO : L.coeffs =O[atTop] fun n : ℕ => (n : ℝ) ^ σ) :
-- imply
  L.summable s := by
-- proof
  apply LSeriesSummable_of_isBigO_rpow (x := σ + 1) hs
  simp only [add_sub_cancel_right]
  exact hO


/--
[DirichletSeries.differentiableOn_of_isBigO_rpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularForms.lean)
-/
theorem DirichletSeries.differentiableOn_of_isBigO_rpow
  {L : DirichletSeries}
  {σ : ℝ}
-- given
  (hO : L.coeffs =O[atTop] fun n : ℕ => (n : ℝ) ^ σ) :
-- imply
  DifferentiableOn ℂ L.eval {s | σ + 1 < s.re} := by
-- proof
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have hab : LSeries.abscissaOfAbsConv L.coeffs ≤ σ + 1 :=
    LSeries.abscissaOfAbsConv_le_of_isBigO_rpow hO
  have hlt : LSeries.abscissaOfAbsConv L.coeffs < ↑s.re := by
    exact lt_of_le_of_lt hab (by exact_mod_cast hs)
  exact (LSeries_hasDerivAt hlt).differentiableAt
end NewformDefinition

namespace SpectralTheorem

/--
[spectral_theorem_commuting_symmetric](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularForms.lean)
-/
theorem spectral_theorem_commuting_symmetric
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
  [DecidableEq (ι → 𝕜)]
  {T : ι → E →ₗ[𝕜] E}
-- given
  (hT : ∀ i, (T i).IsSymmetric)
  (hC : Pairwise (Function.onFun Commute T)) :
-- imply
  DirectSum.IsInternal (fun χ : ι → 𝕜 ↦ ⨅ j, eigenspace (T j) (χ j)) :=
-- proof
  LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT hC


/--
[spectral_theorem_commuting_symmetric_iSup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularForms.lean)
-/
theorem spectral_theorem_commuting_symmetric_iSup
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
  {T : ι → E →ₗ[𝕜] E}
-- given
  (hT : ∀ i, (T i).IsSymmetric)
  (hC : Pairwise (Function.onFun Commute T)) :
-- imply
  ⨆ χ : ι → 𝕜, ⨅ i, eigenspace (T i) (χ i) = ⊤ :=
-- proof
  iSup_iInf_eq_top_of_commute hT hC


/--
[directSum_isInternal_commuting_pair](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularForms.lean)
-/
theorem directSum_isInternal_commuting_pair
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
  {A B : E →ₗ[𝕜] E}
-- given
  (hA : A.IsSymmetric)
  (hB : B.IsSymmetric)
  (hAB : Commute A B) :
-- imply
  DirectSum.IsInternal (fun (i : 𝕜 × 𝕜) ↦ (eigenspace A i.2 ⊓ eigenspace B i.1)) :=
-- proof
  directSum_isInternal_of_commute hA hB hAB
end SpectralTheorem
