module

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeilChatelet.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

public import Def.v1.Atlas.ArithmeticGeometry.code.WeilChatelet
public import Inductive.v1.Atlas.ArithmeticGeometry.code.WeilChatelet

public section

universe u

/-- A *genus-one curve points type* over $k$: `C_pts` is nonempty after base change to the
algebraic closure, and is of arithmetic genus one. -/
class IsGenusOneCurvePoints (k : Type u) [Field k] (C_pts : Type u) : Prop where
  nonempty_over_closure : Nonempty C_pts
  genus_one : IsArithGenus1 k C_pts

/-- Class wrapping the `IsKActionMorphism` predicate as an instance argument; required for the
torsor structure to define an "elliptic curve torsor over $k$". -/
class IsActionMorphismOverk (k : Type u) [Field k]
    (W : WeierstrassCurve k) [W.IsElliptic]
    (E_pts : Type u) [AddCommGroup E_pts]
    (C_pts : Type u) [AddTorsor E_pts C_pts] : Prop where
  action_is_k_morphism : IsKActionMorphism k W E_pts C_pts

/-- A $k$-isomorphism of curve points: a bijection $e$ that is $k$-rational as a map of
algebraic varieties. -/
class IsKIsomorphism (k : Type u) [Field k]
    (C₁_pts C₂_pts : Type u) (e : C₁_pts ≃ C₂_pts) : Prop where
  is_k_rational : IsKRationalMap k C₁_pts C₂_pts e
