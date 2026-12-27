/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Intrinsic.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.DifferentialGeometry.code.Hypersurfaces
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.Hypersurfaces
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Structure.v1.Atlas.DifferentialGeometry.code.Intrinsic

@[expose] public section

noncomputable section

open Matrix Finset BigOperators

variable {n : ℕ}

namespace MovingFrame

open ChristoffelSymbols

def christoffelMatrix (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => ChristoffelSymbols.christoffelSymbol patch x i j k

def matrixPartialDeriv
    (X : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fderiv ℝ X x (Pi.single j 1)

def connectionMatrix (patch : HypersurfacePatch n)
    (X : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  let Xinv := (X x)⁻¹
  let dX := matrixPartialDeriv X x j
  let Γ := christoffelMatrix patch x j
  Xinv * dX + Xinv * Γ * (X x)

def curvatureMatrix (patch : HypersurfacePatch n)
    (X : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (k j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  let A := connectionMatrix patch X
  let dkAj := fderiv ℝ (fun y => A y j) x (Pi.single k 1)
  let djAk := fderiv ℝ (fun y => A y k) x (Pi.single j 1)
  dkAj - djAk + (A x k) * (A x j) - (A x j) * (A x k)

def riemannCurvatureMatrix (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) (k j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fderiv ℝ (fun y => christoffelMatrix patch y j) x (Pi.single k 1) -
  fderiv ℝ (fun y => christoffelMatrix patch y k) x (Pi.single j 1) +
  christoffelMatrix patch x k * christoffelMatrix patch x j -
  christoffelMatrix patch x j * christoffelMatrix patch x k


def metricPartialDeriv (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  matrixPartialDeriv (firstFundamentalForm patch) x j

end MovingFrame

namespace NormalCoordinates

def transformedMetricLinear
    (G B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Bᵀ * G * B

def metricDerivAfterQuadraticChange
    (S T : Fin n → Fin n → Fin n → ℝ) (i j k : Fin n) : ℝ :=
  S i j k - T i j k - T j i k

end NormalCoordinates

namespace RiemannIntrinsic

open MovingFrame

def riemannCurvature (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) (i j k s : Fin n) : ℝ :=
  riemannCurvatureMatrix patch x j k i s

end RiemannIntrinsic

namespace GaussEquation

open ChristoffelSymbols

noncomputable def riemannCurvature {n : ℕ} (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) (i j k s : Fin n) : ℝ :=
  partialDeriv k (fun y => christoffelSymbol patch y i j s) x -
  partialDeriv j (fun y => christoffelSymbol patch y i k s) x +
  ∑ t, (christoffelSymbol patch x i j t * christoffelSymbol patch x k t s -
       christoffelSymbol patch x i k t * christoffelSymbol patch x j t s)

noncomputable def thirdPartialDeriv (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) (i j k : Fin n) : Fin (n + 1) → ℝ :=
  fderiv ℝ (fun y => secondPartialDeriv patch y i j) x (Pi.single k 1)

noncomputable def thirdDerivTangComp (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) (i j k s : Fin n) : ℝ :=
  ((firstFundamentalForm patch x)⁻¹ *ᵥ
    (fun l => (thirdPartialDeriv patch x i j k) ⬝ᵥ (patch.partialDeriv x l))) s

end GaussEquation

namespace IntrinsicCurvatures

noncomputable def exteriorPowerShapeOp (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) (i j k s : Fin n) : ℝ :=
  shapeOperator patch x i k * shapeOperator patch x j s -
  shapeOperator patch x i s * shapeOperator patch x j k

noncomputable def exteriorPowerShapeOpMatrix (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of (fun p q => exteriorPowerShapeOp patch x p.1 p.2 q.1 q.2)

end IntrinsicCurvatures
end
