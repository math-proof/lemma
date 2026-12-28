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
public import Def.v1.Atlas.TheoryOfComputation.code.Decidability.Part10
public import Instance.Decidable.Accepts
public import Structure.Decidability.TuringMachine.ELBA.LBAMachineDesc.Type.DecidableEq.Fintype.LBATuringMachine

@[expose] public section

namespace Decidability

namespace TuringMachine

variable {Γ : Type}

namespace ELBA

open _root_.TuringMachine

variable {Γ : Type}

/-- The language accepted by an LBA description. -/
def LBAMachineDesc.language (d : LBAMachineDesc Γ) : Set (List Γ) :=
  @LBA.language d.Q Γ d.decEq d.lba

end ELBA
end TuringMachine
end Decidability
