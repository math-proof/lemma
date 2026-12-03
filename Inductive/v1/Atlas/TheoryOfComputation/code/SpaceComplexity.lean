/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.BigOperators
public import Def.v1.Atlas.TheoryOfComputation.code.Complexity.Part2
public import Def.v1.Atlas.TheoryOfComputation.code.TuringMachines.Part4
public import Def.v1.Atlas.TheoryOfComputation.code.SharpSAT
public import Def.v1.Atlas.TheoryOfComputation.code.GeographyGame.Part2
public import Def.v1.Atlas.TheoryOfComputation.code.SpaceComplexity.Part2
public import Inductive.v1.Atlas.TheoryOfComputation.code.NPCompleteness
open Computability
open TuringMachine
open NPCompleteness

namespace SpaceComplexity

variable {α : Type*}

/-- **Quantified Boolean Formulas (QBF)**: either a propositional `BoolFormula`, or a
formula with a leading existential or universal quantifier over a variable index. -/
public inductive QBF : Type where
  | body : BoolFormula → QBF
  | exists_ : ℕ → QBF → QBF
  | forall_ : ℕ → QBF → QBF

end SpaceComplexity
