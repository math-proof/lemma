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
public import Def.v1.Atlas.DifferentialAnalysis.code.FourierInversion.Part6
open Real MeasureTheory MeasureTheory.Measure
open scoped FourierTransform ComplexInnerProductSpace SchwartzMap

public section

noncomputable section

namespace FourierInversion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section Isomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

variable {n : ℕ}

attribute [instance] Hs.instNormedAddCommGroup


attribute [instance] Hs.instInnerProductSpace


/-- The norm on `H^s` is defined to equal the `L²` norm of the witness:
`‖u‖_{H^s} = ‖witnessL2 u‖_{L²}`. -/
theorem Hs.norm_witnessL2 (s : ℝ) (u : Hs (n := n) s) :
    ‖u‖ = ‖Hs.witnessL2 s u‖ := rfl


/-- The witness map `Hs (n := n) s → L²` is additive. -/
theorem Hs.witnessL2_add (s : ℝ) (u v : Hs (n := n) s) :
    Hs.witnessL2 s (u + v) = Hs.witnessL2 s u + Hs.witnessL2 s v := by
  show (Hs.equivLp s) (u + v) = (Hs.equivLp s) u + (Hs.equivLp s) v
  simp [show (u + v : Hs (n := n) s) = (Hs.equivLp s).symm
    ((Hs.equivLp s) u + (Hs.equivLp s) v) from rfl]


/-- The witness map `Hs (n := n) s → L²` is `ℂ`-linear. -/
theorem Hs.witnessL2_smul (s : ℝ) (c : ℂ) (u : Hs (n := n) s) :
    Hs.witnessL2 s (c • u) = c • Hs.witnessL2 s u := by
  show (Hs.equivLp s) (c • u) = c • (Hs.equivLp s) u
  simp [show (c • u : Hs (n := n) s) = (Hs.equivLp s).symm
    (c • (Hs.equivLp s) u) from rfl]

end Isomorphism
end FourierInversion
end
