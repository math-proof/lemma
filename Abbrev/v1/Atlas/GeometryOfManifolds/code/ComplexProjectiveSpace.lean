module
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.AdvancedKahler
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.ManifoldDFS
public import Def.v1.Atlas.GeometryOfManifolds.code.ManifoldDFS.Part2
public import Instance.v1.Atlas.GeometryOfManifolds.code.ComplexProjectiveSpace
set_option autoImplicit false
open scoped Manifold ContDiff


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ComplexProjectiveSpace.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

/-- The smooth atlas on $\mathbb{CP}^n$ making it a $(2n)$-dimensional real charted space (via affine charts $U_i = \{[z_0 : \cdots : z_n] : z_i \ne 0\}$). -/
abbrev CPn_Ω (n : ℕ) : ℕ → Type :=
  fun p => ComplexProjectiveSpace n →
    (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin p]→L[ℝ] ℝ)

/-- Vector fields $\mathfrak{X}(\mathbb{CP}^n)$ in the DFS framework. -/
abbrev CPn_VF (n : ℕ) : Type :=
  ComplexProjectiveSpace n → EuclideanSpace ℝ (Fin (2 * n))

end
