module

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Instance.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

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
public import Theorem.v1.Atlas.TensorCategories.code.QBinomial.Part2
public import Notation.v1.Atlas.TensorCategories.code.QuantumSl2Instance
public section
open Coalgebra HopfAlgebra SmallQuantumSl2
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 800000

namespace SmallQuantumSl2Instance

variable (n : ℕ) (k : Type*) [Field k] (q : k)

local notation "A" => SmallQuantumSl2Alg n k q

local notation "KK" => SmallQuantumSl2Alg.K n k q

local notation "EE" => SmallQuantumSl2Alg.E n k q

local notation "FF" => SmallQuantumSl2Alg.F n k q

local notation "Kinv" => SmallQuantumSl2Alg.Kinv n k q

/-- Standing hypotheses needed to construct the Hopf algebra structure on the small
quantum group `u_q(sl_2)`: `n ≥ 2`, `q` is a primitive `n`-th root of unity, and so is `q^2`. -/
class QuantumSl2Hypotheses (n : ℕ) (k : Type*) [Field k] (q : k) : Prop where
  hn : 2 ≤ n
  hq_prim : IsPrimitiveRoot q n
  hq2_prim : IsPrimitiveRoot (q ^ 2) n

end SmallQuantumSl2Instance
