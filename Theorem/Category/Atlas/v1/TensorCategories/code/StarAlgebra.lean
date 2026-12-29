module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.TensorCategories.code.StarAlgebra

public section

open Finset Complex StarAlgWithTrace FusionRing MultifusionRingDef


namespace StarAlgWithTrace

/--
[mul_star_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma mul_star_ne_zero
  {B : StarAlgWithTrace}
  {a : B.carrier}
-- given
  (ha : a ≠ 0) :
-- imply
  a * star a ≠ 0 := by
-- proof
  intro h
  have h1 := B.trace_pos_def a ha
  rw [h, map_zero] at h1
  simp at h1

end StarAlgWithTrace

namespace StarAlgWithTrace

/--
[star_mul_star_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma star_mul_star_self
  {B : StarAlgWithTrace}
  {a : B.carrier} :
-- imply
  star (a * star a) = a * star a := by
-- proof
  rw [star_mul, _root_.star_star]

end StarAlgWithTrace

namespace StarAlgWithTrace

/--
[star_pow_of_star_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma star_pow_of_star_self
  {B : StarAlgWithTrace}
  {a : B.carrier}
  {n : ℕ}
-- given
  (hstar : star a = a) :
-- imply
  star (a ^ n) = a ^ n := by
-- proof
  rw [star_pow, hstar]

end StarAlgWithTrace

namespace StarAlgWithTrace

/--
[sq_ne_zero_of_star_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma sq_ne_zero_of_star_self
  {B : StarAlgWithTrace}
  {a : B.carrier}
-- given
  (ha : a ≠ 0)
  (hstar : star a = a) :
-- imply
  a ^ 2 ≠ 0 := by
-- proof
  rw [sq, show a * a = a * star a from by rw [hstar]]
  exact mul_star_ne_zero (B := B) ha

end StarAlgWithTrace

namespace StarAlgWithTrace

/--
[jacobson_eq_bot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma jacobson_eq_bot
  {B : StarAlgWithTrace}
  [FiniteDimensional ℂ B.carrier] :
-- imply
  Ring.jacobson B.carrier = ⊥ := by
-- proof
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  by_contra h
  set J := Ring.jacobson B.carrier with hJ_def
  have hJ_nilp := IsArtinianRing.isNilpotent_jacobson_bot (R := B.carrier)
  rw [Ideal.jacobson_bot] at hJ_nilp
  obtain ⟨n, hn⟩ := hJ_nilp
  set c := a * star a with hc_def
  have hc_mem : c ∈ J := J.mul_mem_right (star a) ha
  have hc_ne : c ≠ 0 := by
    rw [hc_def]
    exact mul_star_ne_zero (B := B) h
  have hc_star : star c = c := by
    rw [hc_def]
    exact star_mul_star_self (B := B)
  have key : ∀ k : ℕ, c ^ (2 ^ k) ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hc_ne
    | succ k ih =>
      rw [pow_succ, pow_mul]
      exact sq_ne_zero_of_star_self (B := B) ih
        (star_pow_of_star_self (B := B) hc_star)
  have hmem : c ^ (2 ^ n) ∈ J ^ (2 ^ n) := Ideal.pow_mem_pow hc_mem _
  have hzero : J ^ (2 ^ n) = ⊥ := by
    rw [eq_bot_iff]
    exact (Ideal.pow_le_pow_right Nat.lt_two_pow_self.le).trans (le_of_eq hn)
  rw [hzero] at hmem
  exact key n ((Submodule.mem_bot _).mp hmem)

end StarAlgWithTrace

namespace StarAlgWithTrace

/--
[starAlgWithTrace_isSemisimple](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma starAlgWithTrace_isSemisimple
  {B : StarAlgWithTrace}
  [FiniteDimensional ℂ B.carrier] :
-- imply
  @IsSemisimpleRing B.carrier B.instRing := by
-- proof
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  exact jacobson_eq_bot (B := B)
end StarAlgWithTrace


namespace FusionRing

/--
[trace_comm_grC](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma trace_comm_grC
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b : ι → ℂ} :
-- imply
  R.grTraceC (R.grMulC a b) = R.grTraceC (R.grMulC b a) := by
-- proof
  unfold grTraceC grMulC
  simp_rw [R.duality, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [← Equiv.sum_comp R.starEquivC (fun x => a x * b (R.star x))]
  simp only [starEquivC, Equiv.coe_fn_mk, R.star_star]
  congr 1; ext x; ring

end FusionRing

namespace FusionRing

/--
[trace_star_mul_eq_sum_normSq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma trace_star_mul_eq_sum_normSq
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a : ι → ℂ} :
-- imply
  R.grTraceC (R.grMulC a (R.grStarC a)) = ∑ i : ι, (Complex.normSq (a i) : ℂ) := by
-- proof
  unfold grTraceC grMulC grStarC
  simp_rw [R.duality, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, R.star_star]
  congr 1; ext i; rw [mul_conj]

end FusionRing

namespace FusionRing

/--
[trace_star_mul_re](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma trace_star_mul_re
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a : ι → ℂ} :
-- imply
  (R.grTraceC (R.grMulC a (R.grStarC a))).re = ∑ i : ι, Complex.normSq (a i) := by
-- proof
  rw [trace_star_mul_eq_sum_normSq]
  simp [Complex.ofReal_re]

end FusionRing

namespace FusionRing

/--
[trace_pos_def_grC](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma trace_pos_def_grC
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a : ι → ℂ}
-- given
  (ha : a ≠ 0) :
-- imply
  0 < (R.grTraceC (R.grMulC a (R.grStarC a))).re := by
-- proof
  rw [trace_star_mul_re]
  apply (Finset.sum_pos_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (a i))).mpr
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  exact ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

end FusionRing

namespace FusionRing

/--
[Proposition_1_43_4_fusion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
public lemma Proposition_1_43_4_fusion
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι} :
-- imply
  (∀ f : ι → ℂ, R.grStarC (R.grStarC f) = f) ∧ (∀ a b : ι → ℂ, R.grTraceC (R.grMulC a b) = R.grTraceC (R.grMulC b a)) ∧ (∀ a : ι → ℂ, a ≠ 0 → 0 < (R.grTraceC (R.grMulC a (R.grStarC a))).re) := by
-- proof
  exact ⟨by
    intro f; ext i; simp [grStarC, R.star_star],
    fun a b => trace_comm_grC (R := R) (a := a) (b := b),
    fun a ha => trace_pos_def_grC (R := R) (a := a) ha⟩
end FusionRing


/--
[grStarC'_invol](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
private lemma grStarC'_invol
  [DecidableEq ι]
  [Fintype ι]
  {R : MultifusionRingDef ι}
  {f : ι → ℂ} :
  R.grStarC' (R.grStarC' f) = f :=
  MultifusionRingDef.grStarC'_invol R

/--
[grStarC'_anti_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
private lemma grStarC'_anti_mul
  [DecidableEq ι]
  [Fintype ι]
  {R : MultifusionRingDef ι}
  {f g : ι → ℂ} :
  R.grStarC' (R.grMulC' f g) = R.grMulC' (R.grStarC' g) (R.grStarC' f) :=
  MultifusionRingDef.grStarC'_anti_mul R

/--
[trace_star_mul_eq_sum_normSq'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
private lemma trace_star_mul_eq_sum_normSq'
  [DecidableEq ι]
  [Fintype ι]
  {R : MultifusionRingDef ι}
  {a : ι → ℂ} :
  R.grTraceC' (R.grMulC' a (R.grStarC' a)) = ∑ i : ι, (Complex.normSq (a i) : ℂ) :=
  MultifusionRingDef.trace_star_mul_eq_sum_normSq' R

/--
[trace_star_mul_re'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
private lemma trace_star_mul_re'
  [DecidableEq ι]
  [Fintype ι]
  {R : MultifusionRingDef ι}
  {a : ι → ℂ} :
  (R.grTraceC' (R.grMulC' a (R.grStarC' a))).re = ∑ i : ι, Complex.normSq (a i) :=
  MultifusionRingDef.trace_star_mul_re' R

/--
[trace_comm_grC'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
private lemma trace_comm_grC'
  [DecidableEq ι]
  [Fintype ι]
  {R : MultifusionRingDef ι}
  {a b : ι → ℂ} :
  R.grTraceC' (R.grMulC' a b) = R.grTraceC' (R.grMulC' b a) :=
  MultifusionRingDef.trace_comm_grC' R

/--
[trace_pos_def_grC'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
private lemma trace_pos_def_grC'
  [DecidableEq ι]
  [Fintype ι]
  {R : MultifusionRingDef ι}
  {a : ι → ℂ} (ha : a ≠ 0) :
  0 < (R.grTraceC' (R.grMulC' a (R.grStarC' a))).re :=
  MultifusionRingDef.trace_pos_def_grC' R ha


/--
[Proposition_1_43_4](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean)
-/
private lemma Proposition_1_43_4_eq
  [DecidableEq ι]
  [Fintype ι]
  {R : MultifusionRingDef ι} :
-- imply
  (∀ f : ι → ℂ, R.grStarC' (R.grStarC' f) = f) ∧ (∀ f g : ι → ℂ, R.grStarC' (R.grMulC' f g) = R.grMulC' (R.grStarC' g) (R.grStarC' f)) ∧ (∀ a b : ι → ℂ, R.grTraceC' (R.grMulC' a b) = R.grTraceC' (R.grMulC' b a)) ∧ (∀ a : ι → ℂ, a ≠ 0 → 0 < (R.grTraceC' (R.grMulC' a (R.grStarC' a))).re) := by
-- proof
  apply MultifusionRingDef.Proposition_1_43_4 R


-- created on 2026-10-23
end
