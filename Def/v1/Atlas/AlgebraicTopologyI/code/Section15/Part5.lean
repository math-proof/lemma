module
public import Structure.v1.Atlas.AlgebraicTopologyI.code.Section14
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UnitInterval
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section15.Part3
open Topology


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section15.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace SphereInfty

/-- The shift operator $T$ restricted to a continuous self-map of $S^{\infty}$. -/
def TOnSphere : C(Sphere, Sphere) where
  toFun x := ⟨T x.1, T_mem_sphere_set x⟩
  continuous_toFun := by
    have hT_cont : Continuous (T : l2 → l2) := by
      let L : l2 →ₗ[ℝ] l2 :=
        { toFun := T
          map_add' := by
            intro x y
            ext i
            cases i
            · change (0 : ℝ) = shiftRight (x : ℕ → ℝ) 0 + shiftRight (y : ℕ → ℝ) 0
              simp [shiftRight]
            · rename_i n
              change (x : ℕ → ℝ) n + (y : ℕ → ℝ) n =
                shiftRight (x : ℕ → ℝ) (n + 1) + shiftRight (y : ℕ → ℝ) (n + 1)
              simp [shiftRight]
          map_smul' := by
            intro r x
            ext i
            cases i
            · change (0 : ℝ) = r * shiftRight (x : ℕ → ℝ) 0
              simp [shiftRight]
            · rename_i n
              change r * (x : ℕ → ℝ) n = r * shiftRight (x : ℕ → ℝ) (n + 1)
              simp [shiftRight] }
      change Continuous L
      exact AddMonoidHomClass.continuous_of_bound L 1 (fun x => by
        change ‖T x‖ ≤ 1 * ‖x‖
        rw [T_norm, one_mul])
    exact (hT_cont.comp continuous_subtype_val).subtype_mk _


end SphereInfty
