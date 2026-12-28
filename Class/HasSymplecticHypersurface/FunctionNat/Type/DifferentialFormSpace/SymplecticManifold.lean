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
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.ConnectionsCurvature
public import Def.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part8
public import Structure.NormalizedLocalSectionData.ApproxHolomorphicSectionFamily.PointwiseEval_VF.ManifoldDistVF.Nat.Le1
@[expose] public section
open DifferentialFormSpace


/-- Linear-decay variant of the cutoff $\bar\partial$ bound:
$\|\bar\partial s_{k,p}\|_{L^2} \le C_g\, e^{-\lambda k / 3}$. -/
class HasSymplecticHypersurface
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (S : SymplecticManifold Ω VF) : Prop where
  has_holomorphic_peak_sections :
    ∃ (dol : DolbeaultOps (inst := inst))
      (wdn : WeightedDerivSupNorm Ω (inst := inst))
      (k₀ : ℕ) (pe : PointwiseEval Ω VF) (md : ManifoldDist VF)
      (fam : ApproxHolomorphicSectionFamily (inst := inst)),
      1 ≤ k₀ ∧
      IsUniformlyBounded fam ∧ IsApproxHolomorphic fam ∧
      IsUniformlyConcentrated fam ∧
      (∃ (c : ℝ), c > 0 ∧
        ∀ (k : ℕ), k₀ < k → ∀ (p q : VF), md.mdist p q ≤ 1 / Real.sqrt (k : ℝ) →
          c ≤ pe.peval q (fam.section_ k p)) ∧
      (∃ (fam' : ApproxHolomorphicSectionFamily (inst := inst)),
        IsHolomorphicFamily dol fam' ∧
        IsExponentiallyCloseCubeRoot wdn fam fam')
