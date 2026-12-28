/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Decidability.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Countable
public import Mathlib.Computability.Language
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Def.v1.Atlas.TheoryOfComputation.code.TuringMachines.Part4
public import Lemma.Nat.Atlas.v1.TheoryOfComputation.code.TuringMachines
public import Notation.v1.Atlas.TheoryOfComputation.code.Reductions
public import Def.v1.Atlas.TheoryOfComputation.code.Decidability.Part6
public import Structure.Decidability.TuringMachine.TuringMachine.PCPEncoding.FunctionPCPInstance_List.FunctionList_OptionPCPInstance.InjectiveEncode.All_EqDecodeEncode_Some

@[expose] public section

namespace Decidability

namespace TuringMachine

variable {Γ : Type}

namespace TuringMachine

variable {Γ : Type}

variable {Γ : Type}

/-- The Post Correspondence Problem language `PCP = {⟨P⟩ | P has a match}`. By Sipser's
Lecture 10 theorem, this language is undecidable. -/
def PCP (enc : PCPEncoding Γ) : Set (List Γ) :=
  {s | ∃ P : PCPInstance Γ, enc.encode P = s ∧ hasMatch P}

end TuringMachine
end TuringMachine
end Decidability
