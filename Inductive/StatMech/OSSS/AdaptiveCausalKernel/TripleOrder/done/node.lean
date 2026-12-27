/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalKernel.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Data.Finset.Basic
public import Inductive.StatMech.OSSS.AdaptiveCausalKernel.TripleMode.before.flip.after


namespace StatMech.OSSS.AdaptiveCausalKernel

variable {E : Type*} [DecidableEq E]

public inductive TripleOrder : Finset E → Type _
  | done : TripleOrder ∅
  | node {R : Finset E} (e : E) (he : e ∈ R) (mode : TripleMode) (closed opened : TripleOrder (R.erase e)) : TripleOrder R

end StatMech.OSSS.AdaptiveCausalKernel
