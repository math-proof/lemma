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
public import Structure.SelfReference.SelfRefFrameworkExt.SelfRefFramework.TMDescription.All_HaltsWithOutputMachineB_CombineDescQToSelfRefFramework_Encode
@[expose] public section


namespace SelfReference

open TuringMachine
variable {Γ : Type}
/-- A "tape-output" fixed-point witness: a TM `fixedTM` whose output on `input` is
`g input ⟨fixedTM⟩`. This packages the self-referential ability to depend on one's
own code at the tape level, parameterized by an external two-argument map `g`. -/
structure TapeOutputFixedPoint (encode : TMDescription Γ → List Γ) where
  g : List Γ → List Γ → List Γ
  fixedTM : TMDescription Γ
  fixedTM_spec : ∀ (input : List Γ),
    fixedTM.haltsWithOutput input (g input (encode fixedTM))

end SelfReference
