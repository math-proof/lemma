/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/KahlerManifolds.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds.Part4
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.AlmostComplexManifolds
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.ArnoldConjecture
public import Class.HasH1Injectivity.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.CompactLagrangian
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds
public import Structure.IsIntegrableACS.All_EqNijenhuisTensorFieldJstr
public import Structure.IsCompatibleMfd.All_EqΩS.All_ImpNe_0GtΩ
public import Structure.KahlerStructure.SymplecticFormOnMfd.AlmostComplexStructure.IsIntegrableACS.IsCompatibleMfd
public import Structure.NijenhuisTensor.FunctionVFFunctionVFS.All_Eq_NegΙInst
@[expose] public section
open scoped Manifold
open DifferentialFormSpace


/-- `nij` represents the Nijenhuis tensor of $J$, i.e. it equals $[JX, JY] - J[JX, Y] - J[X, JY] - [X, Y]$ as evaluated on $1$-forms. -/
structure IsNijenhuisOf
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [hbr : HasLieBracket Ω VF]
    (J : AlmostComplexStr (inst := inst))
    (nij : NijenhuisTensor J) : Prop where
  nijenhuis_eq : ∀ (X Y : VF) {p : ℕ} (α : Ω (p + 1)),
    inst.ι (nij.N X Y) α =
      inst.ι (hbr.bracket (J.J X) (J.J Y)) α
      - inst.ι (J.J (hbr.bracket (J.J X) Y)) α
      - inst.ι (J.J (hbr.bracket X (J.J Y))) α
      - inst.ι (hbr.bracket X Y) α
  nijenhuis_eq_J : ∀ (X Y : VF) {p : ℕ} (α : Ω (p + 1)),
    inst.ι (J.J (nij.N X Y)) α =
      inst.ι (J.J (hbr.bracket (J.J X) (J.J Y))) α
      - inst.ι (J.J (J.J (hbr.bracket (J.J X) Y))) α
      - inst.ι (J.J (J.J (hbr.bracket X (J.J Y)))) α
      - inst.ι (J.J (hbr.bracket X Y)) α
