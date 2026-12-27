/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/BundleDFS.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Analysis.Complex.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.BundleDFS.Part3
@[expose] public section
open scoped Manifold
open Bundle


/-- Data for the normal bundle of an embedding $\iota : N \hookrightarrow M$: fibers $\mathcal{N}_x$, module structure, and the normal rank. -/
structure NormalBundleData
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN]
    (IN : ModelWithCorners ℝ EN HN)
    (N : Type*) [TopologicalSpace N] [ChartedSpace HN N]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM)
    (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] where
  ι : N → M
  NormalFiber : N → Type*
  instACG : ∀ x, AddCommGroup (NormalFiber x)
  instMod : ∀ x, Module ℝ (NormalFiber x)
  normalRank : ℕ

attribute [instance] NormalBundleData.instACG NormalBundleData.instMod
