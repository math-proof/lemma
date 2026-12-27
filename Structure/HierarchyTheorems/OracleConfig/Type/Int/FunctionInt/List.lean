/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/HierarchyTheorems.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Computability.DFA
public import Def.v1.Atlas.TheoryOfComputation.code.Complexity.Part2
public import Lemma.Nat.Atlas.v1.TheoryOfComputation.code.Complexity
public import Theorem.Nat.Atlas.v1.TheoryOfComputation.code.SpaceComplexity
public import Def.v1.Atlas.TheoryOfComputation.code.SpaceComplexity.Part7
public import Def.v1.Atlas.TheoryOfComputation.code.HierarchyTheorems.Part2
public import Structure.HierarchyTheorems.OracleTM.Type.Set.NotInBlankInputAlpha.Function_Function_FunctionBoolProd.Type.Type.Type.NeQRejectQAccept.Type.SetList
@[expose] public section


namespace HierarchyTheorems

open TuringMachine
/--
A configuration of an oracle TM: the current state, head position on the
two-way infinite tape, the tape contents, and the contents of the auxiliary
**query tape** which holds the string to be tested against the oracle.
-/
structure OracleConfig (Q : Type) (Γ : Type) where
  state : Q
  headPos : ℤ
  tape : ℤ → Γ
  queryTape : List Γ

end HierarchyTheorems
