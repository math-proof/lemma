module
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckRing.Part2
public import Theorem.Category.Atlas.v1.TensorCategories.code.GrothendieckRing
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Group.Opposite
public import Theorem.v1.Atlas.TensorCategories.code.K0Bimodule.Part2
public import Instance.Ring.GrRingOfLemmas
public import Instance.SMul.GrRingOf.K0GroupLemmas
public import Instance.Module.GrRingOf.K0Group
public import Instance.SMul.GrRingOf.Op.K0Group
set_option maxHeartbeats 800000
open Finset FusionRing


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/K0Bimodule.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace FusionRing

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

/-- Coefficients of the right scalar product are computed by `k0ActRight`. -/
@[simp] lemma smul_right_coeff (r : (GrRingOf R)ᵐᵒᵖ) (m : K0Group R) (k : ι) :
    (r • m).coeff k = R.k0ActRight m.coeff r.unop.coeff k := rfl

end FusionRing
