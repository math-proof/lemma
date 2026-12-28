/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SelfReference.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Notation.v1.Atlas.TheoryOfComputation.code.Reductions
public import Def.v1.Atlas.TheoryOfComputation.code.Decidability.Part13
public import Theorem.Nat.Atlas.v1.TheoryOfComputation.code.Decidability
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Set
public import Def.v1.Atlas.TheoryOfComputation.code.SelfReference.Part3
@[expose] public section


namespace SelfReference

open TuringMachine
variable {Γ : Type}
/-- An extension of `SelfRefFramework` exposing a concrete second-stage machine
`machineB` whose halting spec is stated directly in terms of the framework's
function `q`, matching the textbook construction `B(input) = ⟨P_q(input)⟩
⟨machineB⟩`. -/
structure SelfRefFrameworkExt (Γ : Type) extends SelfRefFramework Γ where
  machineB : TMDescription Γ
  machineB_spec : ∀ (input : List Γ),
    machineB.haltsWithOutput input
      (combineDesc (toSelfRefFramework.q input) (toSelfRefFramework.encode machineB))

end SelfReference
