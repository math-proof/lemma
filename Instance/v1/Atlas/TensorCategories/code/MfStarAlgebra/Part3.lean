module
public import Theorem.v1.Atlas.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.BasedRings
public import Abbrev.v1.Atlas.TensorCategories.code.BasedRings
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Def.v1.Atlas.TensorCategories.code.MfStarAlgebra.Part2
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open Finset Complex


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MfStarAlgebra.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace MultifusionRingDef

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : MultifusionRingDef ι)

noncomputable section

namespace MfGrRingOfC

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {R : MultifusionRingDef ι}

private lemma mfGrMulC_scalar_left' (R : MultifusionRingDef ι) (c : ℂ) (f : ι → ℂ) :
    R.mfGrMulC (fun k => if k ∈ R.I₀ then c else 0) f =
      fun k => c * R.mfGrMulC (fun k => if k ∈ R.I₀ then 1 else 0) f k := by
  funext l; unfold MultifusionRingDef.mfGrMulC
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.mul_sum]
  congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j
  split <;> ring

private lemma mfGrMulC_scalar_right' (R : MultifusionRingDef ι) (c : ℂ) (f : ι → ℂ) :
    R.mfGrMulC f (fun k => if k ∈ R.I₀ then c else 0) =
      fun k => c * R.mfGrMulC f (fun k => if k ∈ R.I₀ then 1 else 0) k := by
  funext l; unfold MultifusionRingDef.mfGrMulC
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.mul_sum]
  congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j
  split <;> ring

private lemma sum_ite_mem_eq' (S : Finset ι) (g : ι → ℂ) :
    (∑ i : ι, if i ∈ S then g i else 0) = ∑ i ∈ S, g i := by
  rw [← Finset.sum_filter]; congr 1; ext x; simp

private lemma mfGrMulC_one_left' (R : MultifusionRingDef ι) (f : ι → ℂ) :
    R.mfGrMulC (fun k => if k ∈ R.I₀ then 1 else 0) f = f := by
  funext k; unfold MultifusionRingDef.mfGrMulC
  simp_rw [ite_mul, one_mul, zero_mul]
  conv_lhs =>
    arg 2; ext i
    rw [show (∑ j, (if i ∈ R.I₀ then f j * (R.N i j k : ℂ) else 0)) =
      if i ∈ R.I₀ then ∑ j, f j * (R.N i j k : ℂ) else 0
      from by split_ifs <;> simp_all]
  rw [sum_ite_mem_eq' R.I₀]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hleft : ∀ j : ι, (∑ s ∈ R.I₀, (R.N s j k : ℂ)) = if j = k then 1 else 0 := by
    intro j; exact_mod_cast R.sum_I₀_mul_left j k
  simp_rw [hleft, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma mfGrMulC_one_right' (R : MultifusionRingDef ι) (f : ι → ℂ) :
    R.mfGrMulC f (fun k => if k ∈ R.I₀ then 1 else 0) = f := by
  funext k; unfold MultifusionRingDef.mfGrMulC
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [show (if j ∈ R.I₀ then f i * (R.N i j k : ℂ) else 0) =
      f i * (if j ∈ R.I₀ then (R.N i j k : ℂ) else 0)
      from by split_ifs <;> simp]
  simp_rw [← Finset.mul_sum, sum_ite_mem_eq' R.I₀]
  have hright : ∀ i : ι, (∑ s ∈ R.I₀, (R.N i s k : ℂ)) = if i = k then 1 else 0 := by
    intro i; exact_mod_cast R.sum_I₀_mul_right i k
  simp_rw [hright, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The complexified Grothendieck ring of a multifusion ring is a `ℂ`-algebra. -/
noncomputable instance instAlgebra : Algebra ℂ (MfGrRingOfC R) where
  smul c a := ⟨fun k => c * a.coeff k⟩
  algebraMap := algebraMapRingHom
  commutes' c a := by
    ext k
    change (R.mfGrMulC (fun k => if k ∈ R.I₀ then c else 0) a.coeff) k =
         (R.mfGrMulC a.coeff (fun k => if k ∈ R.I₀ then c else 0)) k
    rw [mfGrMulC_scalar_left' R, mfGrMulC_one_left' R,
        mfGrMulC_scalar_right' R, mfGrMulC_one_right' R]
  smul_def' c a := by
    ext k
    change c * a.coeff k =
         (R.mfGrMulC (fun k => if k ∈ R.I₀ then c else 0) a.coeff) k
    rw [mfGrMulC_scalar_left' R, mfGrMulC_one_left' R]

/-- Star-ring structure on the complexified Grothendieck ring: the anti-involution
given by complex conjugation composed with duality. -/
noncomputable instance instStarRing : StarRing (MfGrRingOfC R) where
  star a := ⟨R.mfGrStarC a.coeff⟩
  star_involutive a := by
    ext k
    show R.mfGrStarC (R.mfGrStarC a.coeff) k = a.coeff k
    unfold MultifusionRingDef.mfGrStarC
    simp [R.star_star]
  star_mul a b := by
    ext k
    change R.mfGrStarC (R.mfGrMulC a.coeff b.coeff) k =
         (R.mfGrMulC (R.mfGrStarC b.coeff) (R.mfGrStarC a.coeff)) k
    unfold MultifusionRingDef.mfGrStarC MultifusionRingDef.mfGrMulC
    simp only [map_sum, map_mul, Complex.conj_natCast]
    conv_rhs =>
      rw [← Equiv.sum_comp R.mfStarEquiv]
      arg 2; ext p; rw [← Equiv.sum_comp R.mfStarEquiv]
    simp only [MultifusionRingDef.mfStarEquiv, Equiv.coe_fn_mk, R.star_star]
    conv_rhs =>
      arg 2; ext j; arg 2; ext i
      rw [show R.N (R.star j) (R.star i) k = R.N i j (R.star k) from by rw [R.star_anti (R.star j) (R.star i) k, R.star_star, R.star_star]]
    rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; ring
  star_add a b := by
    ext k
    show R.mfGrStarC (fun k => a.coeff k + b.coeff k) k =
         R.mfGrStarC a.coeff k + R.mfGrStarC b.coeff k
    unfold MultifusionRingDef.mfGrStarC; simp [map_add]

/-- Compatibility of the star and the `ℂ`-scalar action on the complexified Grothendieck ring. -/
noncomputable instance instStarModule : StarModule ℂ (MfGrRingOfC R) where
  star_smul c a := by
    ext k
    show R.mfGrStarC (fun k => c * a.coeff k) k =
         (starRingEnd ℂ c) * R.mfGrStarC a.coeff k
    unfold MultifusionRingDef.mfGrStarC
    simp [map_mul]

/-- The complexified Grothendieck ring is finite-dimensional over `ℂ`. -/
noncomputable instance instFiniteDimensional : FiniteDimensional ℂ (MfGrRingOfC R) := by
  apply FiniteDimensional.of_surjective
    (show (ι → ℂ) →ₗ[ℂ] MfGrRingOfC R from
      { toFun := fun f => ⟨f⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun c f => rfl })
    (fun ⟨f⟩ => ⟨f, rfl⟩)

end MfGrRingOfC
end
end MultifusionRingDef
