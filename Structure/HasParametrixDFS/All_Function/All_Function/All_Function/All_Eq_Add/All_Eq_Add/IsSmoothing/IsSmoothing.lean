/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HodgeTheory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part8
@[expose] public section
open DifferentialFormSpace


/-- A parametrix (pseudo-inverse) for an operator $L$ on the differential form spaces:
$PL = \mathrm{id} + S_{\text{left}}$ and $LP = \mathrm{id} + S_{\text{right}}$ with
smoothing remainders. -/
structure HasParametrixDFS
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [HasSobolevSpaces Ω VF]
    (L : ∀ {p : ℕ}, Ω (p + 1) → Ω (p + 1)) where
  P : ∀ {p : ℕ}, Ω (p + 1) → Ω (p + 1)
  S_left : ∀ {p : ℕ}, Ω (p + 1) → Ω (p + 1)
  S_right : ∀ {p : ℕ}, Ω (p + 1) → Ω (p + 1)
  PL_eq : ∀ {p : ℕ} (α : Ω (p + 1)), P (L α) = α + S_left α
  LP_eq : ∀ {p : ℕ} (α : Ω (p + 1)), L (P α) = α + S_right α
  S_left_isSmoothing : IsSmoothing (inst := inst) S_left
  S_right_isSmoothing : IsSmoothing (inst := inst) S_right
