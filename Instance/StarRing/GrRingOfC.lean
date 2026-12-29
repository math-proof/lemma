module
public import Theorem.v1.Atlas.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Def.v1.Atlas.TensorCategories.code.StarAlgebraCorollaries.Part2
public import Instance.Ring.GrRingOfC
public import Instance.Algebra.Complex.GrRingOfC
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open Finset Complex

@[expose] public section

namespace FusionRing

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

noncomputable section

namespace GrRingOfC

variable {R : FusionRing ι}

private lemma N_cyclic' (R : FusionRing ι) (i j k : ι) :
    R.N i j (R.star k) = R.N j k (R.star i) := by
  have h := R.assoc i j k R.unit
  simp only [R.duality] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  have : ∀ x : ι, (k = R.star x) = (x = R.star k) :=
    fun x => propext ⟨fun h => by rw [← R.star_star x, h], fun h => by rw [h, R.star_star]⟩
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h

private lemma N_star_reverse' (R : FusionRing ι) (i j k : ι) :
    R.N (R.star j) (R.star i) k = R.N i j (R.star k) := by
  rw [R.N_star_transpose (R.star j) (R.star i) k, R.star_star]
  rw [N_cyclic' R i j k]

/-- The star-ring structure on `GrRingOfC R` defined via the index-dualising involution
`grStarC`. -/
instance instStarRing : StarRing (GrRingOfC R) where
  star a := ⟨R.grStarC a.coeff⟩
  star_involutive a := by
    ext k
    show R.grStarC (R.grStarC a.coeff) k = a.coeff k
    unfold grStarC
    simp [R.star_star]
  star_mul a b := by
    ext k
    change R.grStarC (R.grMulC a.coeff b.coeff) k =
         (R.grMulC (R.grStarC b.coeff) (R.grStarC a.coeff)) k
    unfold grStarC grMulC


    simp only [map_sum, map_mul, Complex.conj_natCast]

    conv_rhs =>
      rw [← Equiv.sum_comp R.starEquivC]
      arg 2; ext p; rw [← Equiv.sum_comp R.starEquivC]
    simp only [starEquivC, Equiv.coe_fn_mk, R.star_star]


    conv_rhs =>
      arg 2; ext j; arg 2; ext i
      rw [show R.N (R.star j) (R.star i) k = R.N i j (R.star k) from N_star_reverse' R i j k]


    rw [Finset.sum_comm]


    congr 1; ext i; congr 1; ext j; ring
  star_add a b := by
    ext k
    show R.grStarC (fun k => a.coeff k + b.coeff k) k =
         R.grStarC a.coeff k + R.grStarC b.coeff k
    unfold grStarC; simp [map_add]

end GrRingOfC
end
end FusionRing
