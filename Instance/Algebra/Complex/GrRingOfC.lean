module
public import Theorem.v1.Atlas.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Def.v1.Atlas.TensorCategories.code.StarAlgebraCorollaries.Part2
public import Instance.Ring.GrRingOfC
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open Finset Complex

@[expose] public section

namespace FusionRing

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

noncomputable section

namespace GrRingOfC

variable {R : FusionRing ι}

private lemma grMulC_scalar_left' (R : FusionRing ι) (c : ℂ) (f : ι → ℂ) :
    R.grMulC (fun k => if k = R.unit then c else 0) f =
      fun k => c * R.grMulC (fun k => if k = R.unit then 1 else 0) f k := by
  funext l; unfold grMulC
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.mul_sum]
  congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j
  split <;> ring

private lemma grMulC_scalar_right' (R : FusionRing ι) (c : ℂ) (f : ι → ℂ) :
    R.grMulC f (fun k => if k = R.unit then c else 0) =
      fun k => c * R.grMulC f (fun k => if k = R.unit then 1 else 0) k := by
  funext l; unfold grMulC
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.mul_sum]
  congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j
  split <;> ring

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

/-- `GrRingOfC R` is a ℂ-algebra via the canonical inclusion `c ↦ c * 1`. -/
instance instAlgebra : Algebra ℂ (GrRingOfC R) where
  smul c a := ⟨fun k => c * a.coeff k⟩
  algebraMap := algebraMapRingHom
  commutes' c a := by
    ext k
    change (R.grMulC (fun k => if k = R.unit then c else 0) a.coeff) k =
         (R.grMulC a.coeff (fun k => if k = R.unit then c else 0)) k
    rw [grMulC_scalar_left' R, R.grMulC_one_left,
        grMulC_scalar_right' R, R.grMulC_one_right]
  smul_def' c a := by
    ext k
    change c * a.coeff k =
         (R.grMulC (fun k => if k = R.unit then c else 0) a.coeff) k
    rw [grMulC_scalar_left' R, R.grMulC_one_left]

end GrRingOfC
end
end FusionRing
