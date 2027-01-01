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
public import Theorem.v1.Atlas.DifferentialAnalysis.code.FourierInversion.Part5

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

/-- The set-level bijection `Hs (n := n) s ≃ L²(ℝⁿ; ℂ)` provided by the witness
function construction. -/
noncomputable def Hs.equivLp (s : ℝ) :
    Hs (n := n) s ≃ MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) where
  toFun := Hs.witnessL2 s
  invFun := Hs.fromL2 s
  left_inv := Hs.witnessL2_fromL2 s
  right_inv := Hs.fromL2_witnessL2 s


/-- Transport the `NormedAddCommGroup` structure from `L²(ℝⁿ; ℂ)` to
`Hs (n := n) s` along the bijection `Hs.equivLp`. -/
@[reducible]
noncomputable def Hs.instNormedAddCommGroup (s : ℝ) : NormedAddCommGroup (Hs (n := n) s) :=
  (Hs.equivLp s).normedAddCommGroup

attribute [instance] Hs.instNormedAddCommGroup


/-- Transport the complex inner-product-space structure from `L²(ℝⁿ; ℂ)` to
`Hs (n := n) s` along the bijection `Hs.equivLp`. The inner product on `H^s` is
`⟨u, v⟩_{H^s} := ⟨witnessL2 u, witnessL2 v⟩_{L²}`. -/
@[reducible]
noncomputable def Hs.instInnerProductSpace (s : ℝ) : InnerProductSpace ℂ (Hs (n := n) s) := by
  letI := (Hs.equivLp (n := n) s).normedAddCommGroup
  letI : NormedSpace ℂ (Hs (n := n) s) := AddEquiv.normedSpace ℂ (Hs.equivLp (n := n) s).addEquiv
  letI : Inner ℂ (Hs (n := n) s) :=
    ⟨fun x y => (inner (𝕜 := ℂ) (Hs.equivLp s x) (Hs.equivLp s y) : ℂ)⟩
  exact {
    norm_sq_eq_re_inner := fun x => by
      show ‖x‖ ^ 2 = RCLike.re (inner (𝕜 := ℂ) (Hs.equivLp s x) (Hs.equivLp s x))
      have h : ‖x‖ = ‖Hs.equivLp s x‖ := rfl
      rw [h]
      exact InnerProductSpace.norm_sq_eq_re_inner (Hs.equivLp s x)
    conj_inner_symm := fun x y => by
      show starRingEnd ℂ (inner (𝕜 := ℂ) (Hs.equivLp s y) (Hs.equivLp s x)) =
           inner (𝕜 := ℂ) (Hs.equivLp s x) (Hs.equivLp s y)
      exact InnerProductSpace.conj_inner_symm (Hs.equivLp s x) (Hs.equivLp s y)
    add_left := fun x y z => by
      show inner (𝕜 := ℂ) (Hs.equivLp s (x + y)) (Hs.equivLp s z) =
           inner (𝕜 := ℂ) (Hs.equivLp s x) (Hs.equivLp s z) +
           inner (𝕜 := ℂ) (Hs.equivLp s y) (Hs.equivLp s z)
      have hadd : (Hs.equivLp s) (x + y) = (Hs.equivLp s) x + (Hs.equivLp s) y := by
        simp [show (x + y : Hs (n := n) s) = (Hs.equivLp s).symm
          ((Hs.equivLp s) x + (Hs.equivLp s) y) from rfl]
      rw [hadd]
      exact inner_add_left _ _ _
    smul_left := fun x y r => by
      show inner (𝕜 := ℂ) (Hs.equivLp s (r • x)) (Hs.equivLp s y) =
           starRingEnd ℂ r * inner (𝕜 := ℂ) (Hs.equivLp s x) (Hs.equivLp s y)
      have hsmul : (Hs.equivLp s) (r • x) = r • (Hs.equivLp s) x := by
        simp [show (r • x : Hs (n := n) s) = (Hs.equivLp s).symm
          (r • (Hs.equivLp s) x) from rfl]
      rw [hsmul]
      exact inner_smul_left _ _ _
  }

end Isomorphism
end FourierInversion
end
