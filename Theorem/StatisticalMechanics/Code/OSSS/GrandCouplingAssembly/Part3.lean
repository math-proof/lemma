module
import all Def.StatisticalMechanics.Code.OSSS.GrandCouplingAssembly
import all Def.StatisticalMechanics.Code.OSSS.GrandCouplingAssembly.Part2
public import Theorem.StatisticalMechanics.Code.OSSS.GrandCoupling.Part3
public import Theorem.StatisticalMechanics.Code.OSSS.LindebergTree.Part6
public import Def.StatisticalMechanics.Code.OSSS.GrandCouplingAssembly.Part2
open scoped BigOperators ENNReal
open Finset MeasureTheory
set_option linter.style.longLine false
set_option linter.unusedSectionVars false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/OSSS/GrandCouplingAssembly.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace OSSS

namespace GrandCouplingAssembly

open OSSS.Monotonic OSSS.Coding OSSS.GrandCoupling StatMech.Probability

variable {E : Type*} [Fintype E] [DecidableEq E]


lemma swEquiv_symm_apply (n s : ℕ) (x : Fin n ⊕ Fin n) :
    (swEquiv n s).symm x = sw n s x := by rfl


end GrandCouplingAssembly
end OSSS
end StatMech
