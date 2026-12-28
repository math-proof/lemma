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
public import Theorem.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part2
@[expose] public section
open DifferentialFormSpace


/-- The Lefschetz operator $L: \Omega^p \to \Omega^{p+2}$, $\alpha \mapsto \omega \wedge \alpha$
on a symplectic manifold; it commutes with $d$. -/
structure LefschetzOp
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (S : SymplecticManifold Ω VF) where
  L_op : ∀ {p : ℕ}, Ω p → Ω (p + 2)
  d_commutes : ∀ {p : ℕ} (α : Ω p), L_op (inst.d α) = inst.d (L_op α)
