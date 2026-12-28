module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms.Part2
public import Def.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part8
public import Structure.ChernConnection.Function.Function.Function.Type.Type.EqMul.EqMul.All_Eq_AddDel_Dbar.Type.Eq_Mul_Del.Eq_Del
public import Theorem.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part4
@[expose] public section
open DifferentialFormSpace


/-- Donaldson's PDE-axiom package: provides cutoff Gaussian data for every
section family, Cauchy estimates for every Green operator, holomorphicity of
the corrected $k=0$ section, and the $L^2$ zero-edge correction bound. -/
class HasDonaldsonPDEData
    (Ω : ℕ → Type*) {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [IsCompactSymplectic Ω VF]
    (wdn : WeightedDerivSupNorm Ω (inst := inst))
    (l2 : L2NormSpace Ω (inst := inst))
    (dol : DolbeaultOps (inst := inst))
    [HasWeitzenbockDecomp Ω l2 dol] where
  cutoffGaussianData : ∀ (fam : ApproxHolomorphicSectionFamily (inst := inst)),
    CutoffGaussianData l2 dol fam
  cauchyEstimates : ∀ (greenOp : HasGreenOperator Ω l2 dol),
    ∀ (r : ℕ), ∃ (C_r : ℝ), C_r > 0 ∧
      ∀ (k : ℕ) (s : Ω 0),
        wdn.weighted_supnorm k r (greenOp.greenCorrection k s) ≤
          C_r * l2.l2norm (greenOp.greenCorrection k s)
  correctionHolAtZero : ∀ (fam : ApproxHolomorphicSectionFamily (inst := inst)) (p : VF),
    dol.delbar (fam.section_ 0 p +
      (HasWeitzenbockDecomp.toHasGreenOperator l2 dol).greenCorrection 0 (fam.section_ 0 p)) = 0
  correctionL2ZeroEdge : ∀ (fam : ApproxHolomorphicSectionFamily (inst := inst))
    (c_G : ℝ) (C_g : ℝ) (lam : ℝ),
    C_g > 0 → lam > 0 →
    (∀ (k : ℕ) (p : VF),
      l2.l2norm (dol.delbar (fam.section_ k p)) ≤
        C_g * Real.exp (-lam * (k : ℝ) ^ ((1 : ℝ) / 3))) →
    ∀ (p : VF),
      l2.l2norm ((HasWeitzenbockDecomp.toHasGreenOperator l2 dol).greenCorrection 0 (fam.section_ 0 p)) ≤
        Real.sqrt c_G * C_g * Real.exp (-lam * (0 : ℝ) ^ ((1 : ℝ) / 3))
