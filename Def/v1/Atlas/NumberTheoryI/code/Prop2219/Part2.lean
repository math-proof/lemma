module
public import Instance.v1.Atlas.NumberTheoryI.code.Ch22WeberLFunction
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.Ch22WeberLFunction
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.AnalyticClassNumber
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Order.ModularLattice
public import Mathlib.Algebra.Group.Subgroup.Order
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Def.v1.Atlas.NumberTheoryI.code.AnalyticClassNumber.Part4
public import Instance.Fintype.BraceI
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.Cor1838
public import Structure.v1.Atlas.NumberTheoryI.code.Prop2219


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Prop2219.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open scoped NumberField

open Complex Finset Section19

namespace RayClassField

universe u

variable {K : Type u} [Field K] [NumberField K]

def WeberLFunction_ext {𝔪 : Modulus K} (χ : RayClassChar K 𝔪) (s : ℂ) : ℂ :=
  ∑ γ : RayClassGroup K 𝔪, (χ γ : ℂ) * rayClassPartialZeta_ext γ s

end RayClassField
end
