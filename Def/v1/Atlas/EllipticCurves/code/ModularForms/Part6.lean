/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularForms.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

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
public import Def.v1.Atlas.EllipticCurves.code.ModularForms.Part5
public import Structure.HeckeAnalyticContinuation.CuspFormData.Nat.PosPartNat.FunctionNatComplex.EqCoeffs_0
public import Structure.EulerProductNewform.NewformData.CuspFormData.EqCoeffsToCuspFormData_1
public import Notation.Data.PNat

@[expose] public section

open scoped CongruenceSubgroup MatrixGroups ModularForm Topology Manifold


namespace EulerProductNewform

open Complex HeckeAnalyticContinuation

/-- The principal Dirichlet character of conductor `N` at the prime `p`: equals
`0` if `p | N` and `1` otherwise. -/
noncomputable def principalDirichletChar (N : ℕ⁺) (p : ℕ) : ℂ :=
  if p ∣ (N : ℕ) then 0 else 1

end EulerProductNewform
