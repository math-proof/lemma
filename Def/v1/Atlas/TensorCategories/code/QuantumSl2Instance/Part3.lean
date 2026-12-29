module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Def.v1.Atlas.TensorCategories.code.QuantumSl2.Part2
public import Theorem.Category.Atlas.v1.TensorCategories.code.QuantumSl2
public import Theorem.v1.Atlas.TensorCategories.code.QuantumSl2Concrete.Part4
public import Instance.QuantumSl2.Type.SmallQuantumSl2Alg
public import Theorem.Category.Atlas.v1.TensorCategories.code.QuantumSl2Concrete
public import Theorem.Category.Atlas.v1.TensorCategories.code.QBinomial
public import Theorem.v1.Atlas.TensorCategories.code.QBinomial.Part2
public import Def.v1.Atlas.TensorCategories.code.QuantumSl2Instance.Part2
public import Class.SmallQuantumSl2Instance.QuantumSl2StructuralAxioms.Nat.Type.Field.Type.QuantumSl2Hypotheses
open Coalgebra HopfAlgebra SmallQuantumSl2
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 800000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Instance.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace SmallQuantumSl2Instance

variable (n : ℕ) (k : Type*) [Field k] (q : k)

local notation "A" => SmallQuantumSl2Alg n k q

local notation "KK" => SmallQuantumSl2Alg.K n k q

local notation "EE" => SmallQuantumSl2Alg.E n k q

local notation "FF" => SmallQuantumSl2Alg.F n k q

local notation "Kinv" => SmallQuantumSl2Alg.Kinv n k q

variable [hyp : QuantumSl2Hypotheses n k q]

include hyp

variable [QuantumSl2StructuralAxioms n k q]

/-- A linear antipode for the small quantum group, extracted from the
structural axioms `QuantumSl2StructuralAxioms`. -/
noncomputable def antipodeLinAux : A →ₗ[k] A :=
  (QuantumSl2StructuralAxioms.antipode_exists (n := n) (k := k) (q := q)).choose

end SmallQuantumSl2Instance
