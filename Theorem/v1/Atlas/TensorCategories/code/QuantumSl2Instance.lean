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
public import Class.v1.Atlas.TensorCategories.code.QuantumSl2Instance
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

/-- A primitive `n`-th root of unity (`n ≥ 2`) is nonzero. -/
lemma q_ne_zero : q ≠ 0 := by
  intro h
  have hpow := hyp.hq_prim.pow_eq_one
  have hn := hyp.hn
  rw [h, zero_pow (by omega : n ≠ 0)] at hpow
  exact zero_ne_one hpow

/-- The relation `(q^2)^n = 1`, from primitivity of `q^2`. -/
lemma q2_pow_n : (q ^ 2) ^ n = 1 := hyp.hq2_prim.pow_eq_one

/-- From `n ≥ 2`, `1 < n`. -/
lemma one_lt_n : 1 < n := by have := hyp.hn; omega

/-- From `n ≥ 2`, `1 ≤ n`. -/
lemma one_le_n : 1 ≤ n := by have := hyp.hn; omega

/-- From `n ≥ 2`, `n ≠ 0`. -/
lemma n_ne_zero : n ≠ 0 := by have := hyp.hn; omega

end SmallQuantumSl2Instance
