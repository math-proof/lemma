module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.ZMultiples
public import Theorem.Geometry.Convex.PickTheorem.Part4


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Convex/PickTheorem.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# Pick's theorem for convex lattice polygons

This file proves Pick's area formula for full-dimensional convex hulls of finite sets of points in
the standard integer lattice. It also supplies the corresponding lattice-triangle theorem.
-/
namespace MetaMathlibExt

open Filter MeasureTheory

open scoped Pointwise

@[expose] noncomputable def pickAffineBasis (u v : Fin 2 → ℤ) (h : pickDet u v ≠ 0) :
    AffineBasis (Fin 3) ℝ (Fin 2 → ℝ) :=
  let t : Affine.Simplex ℝ (Fin 2 → ℝ) 2 :=
    ⟨pickTrianglePoints u v h, pick_trianglePoints_affineIndependent u v h⟩
  AffineBasis.mk (pickTrianglePoints u v h) (pick_trianglePoints_affineIndependent u v h)
    (t.affineSpan_eq_top (by simp))

public theorem pick_coord_eq_basisOf_repr (a : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ))
  (ha0 : a 0 = 0) (j : {i : Fin 3 // i ≠ 0}) (x : Fin 2 → ℝ) :
  a.coord j x = (a.basisOf 0).repr x j := by
  let f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
    ((Finsupp.lapply j).comp (a.basisOf 0).repr.toLinearMap).toAffineMap
  have hfa : f = a.coord j := by
    apply AffineMap.ext_on a.tot
    rintro _ ⟨i, rfl⟩
    obtain rfl | hi := eq_or_ne i 0
    · calc
      f (a 0) = 0 := by simp [f, ha0]
      _ = a.coord (j : Fin 3) (a 0) := (a.coord_apply_ne j.property).symm
    · let q : {i : Fin 3 // i ≠ 0} := ⟨i, hi⟩
      change ((a.basisOf 0).repr (a i)) j = a.coord (j : Fin 3) (a i)
      have hb : a i = a.basisOf 0 q := by simp [q, ha0]
      conv_lhs => rw [hb, Module.Basis.repr_self]
      rw [a.coord_apply, Finsupp.single_apply]
      by_cases hq : q = j
      · have hji : (j : Fin 3) = i := congrArg Subtype.val hq.symm
        simp [hq, hji]
      · have hji : (j : Fin 3) ≠ i := by
          intro hij
          exact hq (Subtype.ext hij.symm)
        simp [hq, hji]
  rw [← hfa]
  rfl

end MetaMathlibExt
