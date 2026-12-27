module
import all Def.v1.Atlas.EllipticCurves.code.Lattice.Part2
import Lemma.Complex.Atlas.v1.EllipticCurves.code.EisensteinSeries
import all Def.v1.Atlas.EllipticCurves.code.Theorem151
import all Theorem.Complex.Atlas.v1.EllipticCurves.code.WeierstrassP
public import Def.v1.Atlas.EllipticCurves.code.WeierstrassP
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.WeierstrassP
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.Uniformization
public import Def.v1.Atlas.EllipticCurves.code.Uniformization
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Instance.v1.Atlas.EllipticCurves.code.Theorem151
open Complex


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Theorem151.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

namespace ComplexLattice

variable (L : ComplexLattice)

/-- The uniformization map on a non-lattice point: send `z ∉ L` to the affine
point `(℘(z), ℘'(z)/2)` of `E_L`. -/
def PhiAux (z : ℂ) (hz : z ∉ (L.lattice : Set ℂ)) : L.ELPoint :=
  WeierstrassCurve.Affine.Point.some
    (L.weierstrassPFun z) (L.derivWeierstrassPFun z / 2)
    (by
      have hd : L.ellipticCurveEL_affine.Δ = L.discriminantLattice := by
        unfold discriminantLattice ellipticCurveEL_affine ellipticCurveEL WeierstrassCurve.toAffine
        simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
        (hd.symm ▸ discriminantLattice_ne_zero' L : L.ellipticCurveEL_affine.Δ ≠ 0)).mp
      rw [WeierstrassCurve.Affine.equation_iff]
      have h := weierstrassPFun_differentialEquation hz
      rw [g₂Fun_eq, g₃Fun_eq] at h
      simp only [ellipticCurveEL_affine, ellipticCurveEL, WeierstrassCurve.toAffine,
        zero_mul, add_zero, div_pow, h]
      ring)

end ComplexLattice
end
