/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/EllipticCurves.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.LinearAlgebra.Lagrange
public import Instance.v1.Atlas.ArithmeticGeometry.code.CompleteVarieties
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.CompleteVarieties
public import Lemma.Scheme.Atlas.v1.ArithmeticGeometry.code.RationalLineCriterion
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.ProjectiveComplete
public import Def.v1.Atlas.ArithmeticGeometry.code.RationalLineCriterion
public import Structure.v1.Atlas.ArithmeticGeometry.code.ProjectiveComplete
public import Def.v1.Atlas.ArithmeticGeometry.code.EllipticCurves
public import Class.IsAlgebraicGroup.OutParamType.Field.Type.TopologicalSpace.Group

public section

universe u

attribute [instance] IsAlgebraicGroup.toIsTopologicalGroup


theorem IsProjectiveVariety.complete (k : Type u) [Field k] (V : Type u) [TopologicalSpace V]
  [IsProjectiveVariety k V] : IsCompleteVariety V := by
  obtain ⟨_, algV, hcarrier, htop, _⟩ := IsProjectiveVariety.exists_algVariety_projective (k := k) (V := V)
  subst hcarrier
  have : ‹TopologicalSpace algV.carrier› = algV.topInst := htop.symm
  subst this
  have := algV.noethProduct (ULift.{u} Unit)
  have : TopologicalSpace.NoetherianSpace algV.carrier :=
    TopologicalSpace.noetherianSpace_of_surjective
      (Prod.fst : algV.carrier × ULift.{u} Unit → algV.carrier)
      continuous_fst (fun x => ⟨(x, ⟨()⟩), rfl⟩)
  exact ⟨inferInstance, fun _ _ _ => isClosedMap_snd_of_compactSpace⟩
