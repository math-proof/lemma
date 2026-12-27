module
public import Def.v1.Atlas.ArithmeticGeometry.code.WeilChatelet.Part2
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.WeilChatelet
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.JInvariant
public import Def.v1.Atlas.ArithmeticGeometry.code.JInvariant.Part3
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Def.v1.Atlas.ArithmeticGeometry.code.TorsorIffJacobian
set_option autoImplicit false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/TorsorIffJacobian.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

universe u
/-- The transported torsor obtained from `addTorsorOfEquiv` is automatically a $k$-action
morphism. -/
theorem isKActionMorphism_of_equiv (k : Type u) [Field k]
    (W : WeierstrassCurve k) [W.IsElliptic]
    (E_pts : Type u) [AddCommGroup E_pts]
    (C_pts : Type u) [_hne : Nonempty C_pts]
    (φ : C_pts ≃ E_pts) :
    @IsKActionMorphism k _ W _ E_pts _ C_pts (addTorsorOfEquiv E_pts C_pts φ) := by sorry

/-- The torsor obtained from a bijection $\varphi \colon C \simeq E$ satisfies the
`IsActionMorphismOverk` axiom. -/
theorem IsActionMorphismOverk.ofEquiv (k : Type u) [Field k]
    (W : WeierstrassCurve k) [W.IsElliptic]
    (E_pts : Type u) [AddCommGroup E_pts]
    (C_pts : Type u) [hne : Nonempty C_pts]
    (φ : C_pts ≃ E_pts) :
    @IsActionMorphismOverk _ _ W _ E_pts _ C_pts (addTorsorOfEquiv E_pts C_pts φ) := by
  letI : AddTorsor E_pts C_pts := addTorsorOfEquiv E_pts C_pts φ
  exact ⟨isKActionMorphism_of_equiv k W E_pts C_pts φ⟩


variable {k : Type u} [Field k] {W : WeierstrassCurve k} [W.IsElliptic]
  {E_pts : Type u} [AddCommGroup E_pts] {C_pts : Type u}


/-- The bijection $\varphi \colon C \to E$ induced from a Galois-compatible map gives an
`IsActionMorphismOverk` instance, i.e. the resulting $E$-action on $C$ is a $k$-morphism. -/
theorem isActionMorphismOverk_of_galoisCompat
    (k : Type u) [Field k]
    (W : WeierstrassCurve k) [W.IsElliptic]
    (E_pts : Type u) [AddCommGroup E_pts]
    (C_pts : Type u) [hne : Nonempty C_pts]
    (φ : C_pts ≃ E_pts) :
    @IsActionMorphismOverk _ _ W _ E_pts _ C_pts (addTorsorOfEquiv E_pts C_pts φ) :=
  IsActionMorphismOverk.ofEquiv k W E_pts C_pts φ

end
