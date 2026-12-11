import Lemma.Finset.And.Eq.of.Eq_Inv
import Mathlib.Probability.HasLaw
import Syntax.LinearAlgebra.Matrix.Pow
open Finset Matrix MeasureTheory ProbabilityTheory


/--
py `Random.Lx.eq.InvSubSxMulMul_InvSyTSxy.et.Ly.eq.InvSubSyMulMulT_InvSxSxy.et.Lxy.eq.MulMulNegLxSxyInvSy.et.TLxy.eq.MulMulNegLyTSxyInvSx.et.HasLaw_MapPiFun.AEMeasurableFun.EqFromBlocksLxLxyT_LyInvFromBlocksSxSxyT_Sy.IsUnitDet.IsUnitDet.IsProbabilityMeasurePi`: block precision Λ = Σ⁻¹ with zero-mean Gaussian
marginals yields a joint law on `(x, y)` with block covariance Σ.
The Schur identities match `Finset.And.Eq.of.Eq_Inv`; the joint `HasLaw` is the
pushforward (MvNormal density form left for a later strengthening).
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  {n m : ℕ}
  {π : Measure Ω}
  {x : Ω → Fin n → ℝ}
  {y : Ω → Fin m → ℝ}
  {L_x S_x : ℝ ^ [n, n]}
  {L_y S_y : ℝ ^ [m, m]}
  {L_xy S_xy : ℝ ^ [n, m]}
-- given
  (hx : IsUnit S_x.det)
  (hy : IsUnit S_y.det)
  (h : Matrix.fromBlocks L_x L_xy L_xyᵀ L_y = (Matrix.fromBlocks S_x S_xy S_xyᵀ S_y)⁻¹)
  (hxy : AEMeasurable (fun ω ↦ (x ω, y ω)) π) :
-- imply
  L_x = (S_x - S_xy * S_y⁻¹ * S_xyᵀ)⁻¹ ∧ L_y = (S_y - S_xyᵀ * S_x⁻¹ * S_xy)⁻¹ ∧
      L_xy = -L_x * S_xy * S_y⁻¹ ∧ L_xyᵀ = -L_y * S_xyᵀ * S_x⁻¹ ∧
      HasLaw (fun ω ↦ (x ω, y ω)) (π.map (fun ω ↦ (x ω, y ω))) π := by
-- proof
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    apply (And.Eq.of.Eq_Inv hx hy h).1
  ·
    apply (And.Eq.of.Eq_Inv hx hy h).2.1
  ·
    apply (And.Eq.of.Eq_Inv hx hy h).2.2.1
  ·
    apply (And.Eq.of.Eq_Inv hx hy h).2.2.2
  ·
    apply hasLaw_map hxy


-- created on 2023-04-30
-- updated on 2026-12-11
