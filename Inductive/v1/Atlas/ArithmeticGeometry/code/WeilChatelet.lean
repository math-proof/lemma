module
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Logic.Equiv.Defs


/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeilChatelet.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe u

/-- A $k$-rational map between two curve point types, encoded as an inductive closure under
identity, symmetry, and composition. -/
public inductive IsKRationalMap (k : Type u) [Field k] :
    (C₁_pts C₂_pts : Type u) → (C₁_pts ≃ C₂_pts) → Prop where
  | refl_equiv (C_pts : Type u) :
      IsKRationalMap k C_pts C_pts (Equiv.refl C_pts)
  | symm_equiv {C₁_pts C₂_pts : Type u} {e : C₁_pts ≃ C₂_pts} :
      IsKRationalMap k C₁_pts C₂_pts e → IsKRationalMap k C₂_pts C₁_pts e.symm
  | trans_equiv {C₁_pts C₂_pts C₃_pts : Type u}
      {e₁₂ : C₁_pts ≃ C₂_pts} {e₂₃ : C₂_pts ≃ C₃_pts} :
      IsKRationalMap k C₁_pts C₂_pts e₁₂ → IsKRationalMap k C₂_pts C₃_pts e₂₃ →
      IsKRationalMap k C₁_pts C₃_pts (e₁₂.trans e₂₃)

