module
public import Def.v1.Atlas.ArithmeticGeometry.code.WeilChatelet.Part2
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.WeilChatelet
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.GaloisCohomology
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.SeparableClosure
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part9
public import Abbrev.Type.WeierstrassCurve.Type
public import Structure.v1.Atlas.ArithmeticGeometry.code.WCGroupH1


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WCGroupH1.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

universe u

open GaloisCohomology

/-- Torsor equivalence, as in Atlas WeilChatelet. -/
@[expose]
def ETorsor.setoid {k : Type u} [Field k] {W : WeierstrassCurve k} [W.IsElliptic]
    {E_pts : Type u} [AddCommGroup E_pts] : Setoid (ETorsor k W E_pts) where
  r := ETorsor.Equiv
  iseqv := by
    constructor
    · intro T
      exact ⟨Equiv.refl _, ⟨.refl_equiv _⟩, fun _ _ => rfl⟩
    · rintro T U ⟨e, hk, h⟩
      refine ⟨e.symm, ⟨.symm_equiv hk.is_k_rational⟩, ?_⟩
      letI := T.torsor.toAddTorsor
      letI := U.torsor.toAddTorsor
      intro p q
      apply e.injective
      rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
    · rintro T U V ⟨e, he, h⟩ ⟨f, hf, h₂⟩
      refine ⟨e.trans f, ⟨.trans_equiv he.is_k_rational hf.is_k_rational⟩, ?_⟩
      letI := T.torsor.toAddTorsor
      letI := U.torsor.toAddTorsor
      letI := V.torsor.toAddTorsor
      intro p q
      simp only [Equiv.trans_apply, h, h₂]

attribute [local instance] ETorsor.setoid

/-- The *Weil-Châtelet set* of $E/k$: the set of $E$-torsors over $k$ up to $k$-isomorphism,
realised as the quotient of `ETorsor` by the equivalence relation. -/
@[expose]
def WC (k : Type u) [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
    (E_pts : Type u) [AddCommGroup E_pts] : Type (u + 1) :=
  Quotient (ETorsor.setoid (k := k) (W := W) (E_pts := E_pts))

/-- Explicit bijection $\mathrm{WC}(E/k) \simeq H^1(G, E_{\mathrm{pts}})$ given a choice of
`WCH1Data`. -/
noncomputable def wc_h1_setEquiv {k : Type u} [Field k] {W : WeierstrassCurve k} [W.IsElliptic]
    {E_pts : Type u} [AddCommGroup E_pts]
    {G : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace E_pts] [DistribMulAction G E_pts]
    [ContinuousAdd E_pts] [ContinuousNeg E_pts] [ContinuousSMul G E_pts]
    (data : WCH1Data k W E_pts G) :
    WC k W E_pts ≃ H1 G E_pts := by
  have hwd : ∀ (T₁ T₂ : ETorsor k W E_pts),
      T₁ ≈ T₂ → data.cocycleMap T₁ = data.cocycleMap T₂ :=
    data.cocycleMap_wellDefined
  let f : WC k W E_pts → H1 G E_pts :=
    Quotient.lift data.cocycleMap hwd
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using Quotient.ind
      induction b using Quotient.ind
      exact Quotient.sound (data.cocycleMap_injective _ _ hab)
    · intro h
      obtain ⟨T, hT⟩ := data.cocycleMap_surjective h
      exact ⟨Quotient.mk _ T, hT⟩
  exact Equiv.ofBijective f hbij

/-- Transport the abelian group structure on $H^1$ to `WC` via the bijection of
`wc_h1_setEquiv`, making `WC k W E_pts` into an `AddCommGroup`. -/
@[reducible] noncomputable def WC.addCommGroupOfData {k : Type u} [Field k]
    {W : WeierstrassCurve k} [W.IsElliptic]
    {E_pts : Type u} [AddCommGroup E_pts]
    {G : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace E_pts] [DistribMulAction G E_pts]
    [ContinuousAdd E_pts] [ContinuousNeg E_pts] [ContinuousSMul G E_pts]
    (data : WCH1Data k W E_pts G) :
    AddCommGroup (WC k W E_pts) :=
  (wc_h1_setEquiv data).addCommGroup

/-- The Weil-Châtelet group is isomorphic, as an additive group, to $H^1(G, E_{\mathrm{pts}})$,
once we transport the group structure via the bijection of `wc_h1_setEquiv`. -/
noncomputable def wc_h1_equiv {k : Type u} [Field k] {W : WeierstrassCurve k} [W.IsElliptic]
    {E_pts : Type u} [AddCommGroup E_pts]
    {G : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace E_pts] [DistribMulAction G E_pts]
    [ContinuousAdd E_pts] [ContinuousNeg E_pts] [ContinuousSMul G E_pts]
    (data : WCH1Data k W E_pts G) :
    letI := WC.addCommGroupOfData data
    WC k W E_pts ≃+ H1 G E_pts :=
  letI := WC.addCommGroupOfData data
  (wc_h1_setEquiv data).addEquiv

end
