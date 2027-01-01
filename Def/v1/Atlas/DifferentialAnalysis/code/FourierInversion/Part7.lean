/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierInversion.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Instance.v1.Atlas.DifferentialAnalysis.code.TestFunctions
public import Theorem.Real.Atlas.v1.DifferentialAnalysis.code.TestFunctions
public import Theorem.Real.Atlas.v1.DifferentialAnalysis.code.SobolevEmbedding
public import Theorem.Real.Atlas.v1.DifferentialAnalysis.code.SchwartzRepresentation
public import Def.v1.Atlas.DifferentialAnalysis.code.SobolevEmbedding.Part5
public import Theorem.v1.Atlas.DifferentialAnalysis.code.SchwartzRepresentation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Fourier.LpSpace
public import Theorem.v1.Atlas.DifferentialAnalysis.code.FourierInversion.Part6

@[expose] public section

open Real MeasureTheory MeasureTheory.Measure
open scoped FourierTransform ComplexInnerProductSpace SchwartzMap


noncomputable section

namespace FourierInversion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section Isomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

variable {n : ℕ}

attribute [instance] Hs.instNormedAddCommGroup


attribute [instance] Hs.instInnerProductSpace


/-- The "Fourier-weight" linear isometric equivalence between `H^s(ℝⁿ)` and
`L²(ℝⁿ; ℂ)` sending each `u` to its `L²` witness `⟨ξ⟩^s · 𝓕u`. This is the
fundamental Hilbert-space identification underlying the definition of
`H^s`. -/
noncomputable def fourierWeightEquiv (s : ℝ) :
    Hs (n := n) s ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearIsometryEquiv.ofSurjective
    ({ toLinearMap :=
        { toFun := Hs.witnessL2 s
          map_add' := Hs.witnessL2_add s
          map_smul' := Hs.witnessL2_smul s }
       norm_map' := fun u => (Hs.norm_witnessL2 s u).symm } : Hs (n := n) s →ₗᵢ[ℂ]
         MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun f => ⟨Hs.fromL2 s f, Hs.fromL2_witnessL2 s f⟩)

/-- The Sobolev duality identification: `H^{-s} ≃ (H^s)'` as anti-linear
isometric equivalences, obtained by composing the two Fourier-weight
isometries with the Riesz representation `H^s ≃ (H^s)'`. This is part of
Proposition 9.8 of Melrose. -/
noncomputable def dualIdentification (s : ℝ) :
    Hs (n := n) (-s) ≃ₗᵢ⋆[ℂ] (Hs (n := n) s →L[ℂ] ℂ) := by
  letI : CompleteSpace (Hs (n := n) s) :=
    (completeSpace_congr (e := (fourierWeightEquiv s).toEquiv)
      (fourierWeightEquiv s).isometry.isUniformEmbedding).mpr inferInstance
  exact ((fourierWeightEquiv (-s)).trans (fourierWeightEquiv s).symm).trans
    (InnerProductSpace.toDual ℂ (Hs (n := n) s))

end Isomorphism
end FourierInversion
end
