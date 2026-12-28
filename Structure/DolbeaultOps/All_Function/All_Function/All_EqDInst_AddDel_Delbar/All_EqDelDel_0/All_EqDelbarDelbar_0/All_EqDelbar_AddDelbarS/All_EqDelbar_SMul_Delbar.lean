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
public import Structure.IsNijenhuisOf.All_Eq_SubSub_ΙInstJ_BracketHbr_J.All_Eq_SubSub_ΙInstJ_J_BracketHbr_J
public import Structure.IsIntegrable.All_EqΙInstNNij
public import Structure.IsKahler.Any_AndIsNijenhuisOf.IsCompatibleACS
@[expose] public section
open scoped Manifold
open DifferentialFormSpace


/-- The Dolbeault operators $\partial$ and $\bar\partial$ on a complex manifold, satisfying $d = \partial + \bar\partial$, $\partial^2 = 0$, $\bar\partial^2 = 0$. -/
structure DolbeaultOps
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF] where
  del : ∀ {p : ℕ}, Ω p → Ω (p + 1)
  delbar : ∀ {p : ℕ}, Ω p → Ω (p + 1)
  decomp : ∀ {p : ℕ} (α : Ω p), inst.d α = del α + delbar α
  del_sq : ∀ {p : ℕ} (α : Ω p), del (del α) = 0
  delbar_sq : ∀ {p : ℕ} (α : Ω p), delbar (delbar α) = 0
  delbar_add : ∀ {p : ℕ} (α β : Ω p), delbar (α + β) = delbar α + delbar β
  delbar_smul : ∀ {p : ℕ} (r : ℝ) (α : Ω p), delbar (r • α) = r • delbar α
