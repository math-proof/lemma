module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Def.v1.Atlas.EllipticCurves.code.TorsionEndomorphism.Part3
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.TorsionEndomorphism
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.GroupTheory.Archimedean
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Def.v1.Atlas.EllipticCurves.code.EndomorphismAlgebra.Part3
public import Instance.Nontrivial.Type

public section

open NumberField Module
open scoped Quaternion
open Module
open TensorProduct
open WeierstrassCurve.Affine


/--
[ringOfIntegers_isOrder](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem ringOfIntegers_isOrder
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  IsOrder K (integralClosure ℤ K).toSubring := by
-- upstream gap: legacy proof adaptation deferred (atlas-lean v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
  sorry
/--
[mem_conductorOrder_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem mem_conductorOrder_iff
  {d : ℤ}
  {f : ℕ}
  {z : ℤ√d} :
-- imply
  z ∈ conductorOrder d f ↔ (f : ℤ) ∣ z.im :=
-- proof
  Iff.rfl


/--
[conductorOrder_le_of_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem conductorOrder_le_of_dvd
  {d : ℤ}
  {f₁ f₂ : ℕ}
-- given
  (h : f₂ ∣ f₁) :
-- imply
  conductorOrder d f₁ ≤ conductorOrder d f₂ := by
-- proof
  intro z hz
  simp only [mem_conductorOrder_iff] at *
  exact dvd_trans (Int.natCast_dvd_natCast.mpr h) hz


/--
[conductorOrder_fg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem conductorOrder_fg
  {d : ℤ}
  {f : ℕ} :
-- imply
  (conductorOrder d f).toAddSubgroup.toIntSubmodule.FG := by
-- proof
  refine ⟨{(1 : ℤ√d), ⟨0, ↑f⟩}, ?_⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    obtain rfl | rfl := hx
    · show (↑f : ℤ) ∣ (1 : ℤ√d).im; simp
    · show (↑f : ℤ) ∣ (⟨0, ↑f⟩ : ℤ√d).im; simp
  · intro z hz
    change (↑f : ℤ) ∣ z.im at hz
    obtain ⟨k, hk⟩ := hz
    have : z = z.re • (1 : ℤ√d) + k • (⟨0, ↑f⟩ : ℤ√d) := by
      ext <;> simp [hk, mul_comm]
    rw [this]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))


/--
[intCast_mem_subring](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem intCast_mem_subring
  {d : ℤ}
  {S : Subring (ℤ√d)}
  {n : ℤ} :
-- imply
  (n : ℤ√d) ∈ S := by
-- proof
  have : (n : ℤ√d) = n • (1 : ℤ√d) := by simp
  rw [this]; exact S.zsmul_mem S.one_mem n


/--
[mem_subring_of_dvd_im](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem mem_subring_of_dvd_im
  {d : ℤ}
  {S : Subring (ℤ√d)}
  {a : ℤ}
  {z : ℤ√d}
-- given
  (ha : (⟨0, a⟩ : ℤ√d) ∈ S)
  (hdvd : a ∣ z.im) :
-- imply
  z ∈ S := by
-- proof
  obtain ⟨k, hk⟩ := hdvd
  have h1 : z = (z.re : ℤ√d) + k • (⟨0, a⟩ : ℤ√d) := by
    ext <;> simp [hk, mul_comm]
  rw [h1]
  exact S.add_mem (intCast_mem_subring (S := S) (n := z.re)) (S.zsmul_mem ha k)


/--
[conductorOrder_isOrder](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem conductorOrder_isOrder
  {d : ℤ}
  {f : ℕ}
-- given
  (hf : 0 < f) :
-- imply
  (conductorOrder d f).toAddSubgroup.toIntSubmodule.FG ∧ (∃ z ∈ conductorOrder d f, z.im ≠ 0) :=
-- proof
  ⟨conductorOrder_fg (f := f), ⟨⟨0, f⟩, dvd_refl _, by positivity⟩⟩


/--
[exists_conductor_of_subring](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem exists_conductor_of_subring
  {d : ℤ}
  {S : Subring (ℤ√d)}
-- given
  (hS : ∃ z ∈ S, z.im ≠ 0) :
-- imply
  ∃ f : ℕ, 0 < f ∧ S = conductorOrder d f := by
-- upstream gap: legacy proof adaptation deferred (atlas-lean v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
  sorry
/--
[orders_eq_conductorOrders](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem orders_eq_conductorOrders
  {d : ℤ} :
-- imply
  ∀ S : Subring (ℤ√d), (S.toAddSubgroup.toIntSubmodule.FG ∧ ∃ z ∈ S, z.im ≠ 0) ↔ ∃ f : ℕ, 0 < f ∧ S = conductorOrder d f := by
-- proof
  intro S
  constructor
  · exact fun ⟨_, h⟩ => exists_conductor_of_subring (S := S) h
  · rintro ⟨f, hf, rfl⟩
    exact conductorOrder_isOrder (f := f) hf


/--
[qI_mul_qI](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem qI_mul_qI
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  qI a b * qI a b = (a : ℍ[k, a, b]) := by
-- proof
  ext <;> simp [QuaternionAlgebra.mk_mul_mk]


/--
[qJ_mul_qJ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem qJ_mul_qJ
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  qJ a b * qJ a b = (b : ℍ[k, a, b]) := by
-- proof
  ext <;> simp [QuaternionAlgebra.mk_mul_mk]


/--
[qI_mul_qJ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem qI_mul_qJ
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  qI a b * qJ a b = qK a b := by
-- proof
  ext <;> simp [QuaternionAlgebra.mk_mul_mk]


/--
[qJ_mul_qI](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem qJ_mul_qI
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  qJ a b * qI a b = -(qK a b) := by
-- proof
  ext <;> simp [QuaternionAlgebra.mk_mul_mk]


/--
[qI_mul_qJ_eq_neg_qJ_mul_qI](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem qI_mul_qJ_eq_neg_qJ_mul_qI
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  qI a b * qJ a b = -(qJ a b * qI a b) := by
-- proof
  ext <;> simp [QuaternionAlgebra.mk_mul_mk]


/--
[finrank_eq_four](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem finrank_eq_four
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  finrank k ℍ[k, a, b] = 4 := by
-- upstream gap: legacy proof adaptation deferred (atlas-lean v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
  sorry
/--
[reducedTrace_mk](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem reducedTrace_mk
  [Field k]
  {a b : k}
  [Field k]
  {a b : k}
  {r x y z : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  reducedTrace a b ⟨r, x, y, z⟩ = 2 * r := by
-- upstream gap: legacy proof adaptation deferred (atlas-lean v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
  sorry
/--
[reducedTrace_coe](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem reducedTrace_coe
  [Field k]
  {a b : k}
  {c : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  reducedTrace a b (c : ℍ[k, a, b]) = 2 * c := by
-- upstream gap: legacy proof adaptation deferred (atlas-lean v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
  sorry
/--
[basis_i_mul_i](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem basis_i_mul_i
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  (quatBasis a b).i * (quatBasis a b).i = a • (1 : ℍ[k, a, b]) + (0 : k) • (quatBasis a b).i :=
-- proof
  (quatBasis a b).i_mul_i


/--
[basis_j_mul_j](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem basis_j_mul_j
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  (quatBasis a b).j * (quatBasis a b).j = b • (1 : ℍ[k, a, b]) :=
-- proof
  (quatBasis a b).j_mul_j


/--
[basis_i_mul_j](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem basis_i_mul_j
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  (quatBasis a b).i * (quatBasis a b).j = (quatBasis a b).k :=
-- proof
  (quatBasis a b).i_mul_j


/--
[basis_j_mul_i](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem basis_j_mul_i
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  (quatBasis a b).j * (quatBasis a b).i = (0 : k) • (quatBasis a b).j - (quatBasis a b).k :=
-- proof
  (quatBasis a b).j_mul_i


/--
[hamilton_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem hamilton_eq
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  Quaternion ℝ = ℍ[ℝ, -1, -1] :=
-- proof
  rfl


/--
[hamilton_i_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem hamilton_i_sq
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  qI (-1 : ℝ) (-1) * qI (-1 : ℝ) (-1) = (-1 : ℍ[ℝ, -1, -1]) := by
-- proof
  ext <;> simp [QuaternionAlgebra.mk_mul_mk]


/--
[hamilton_j_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem hamilton_j_sq
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  qJ (-1 : ℝ) (-1) * qJ (-1 : ℝ) (-1) = (-1 : ℍ[ℝ, -1, -1]) := by
-- proof
  ext <;> simp [QuaternionAlgebra.mk_mul_mk]


/--
[hamilton_ij_eq_neg_ji](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem hamilton_ij_eq_neg_ji
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  qI (-1 : ℝ) (-1) * qJ (-1 : ℝ) (-1) = -(qJ (-1 : ℝ) (-1) * qI (-1 : ℝ) (-1)) := by
-- proof
  ext <;> simp [QuaternionAlgebra.mk_mul_mk]


/--
[hamilton_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem hamilton_finrank
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  finrank ℝ (Quaternion ℝ) = 4 :=
-- proof
  Quaternion.finrank_eq_four


/--
[hamilton_not_commutative](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem hamilton_not_commutative
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  ¬ ∀ (a b : Quaternion ℝ), a * b = b * a := by
-- proof
  intro h
  have h1 := h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
  exact absurd (congr_arg QuaternionAlgebra.imK h1) (by norm_num)


/--
[reducedNorm_mk](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem reducedNorm_mk
  [Field k]
  {a b : k}
  [Field k]
  {a b : k}
  {r x y z : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  reducedNorm a b ⟨r, x, y, z⟩ = r * r - a * (x * x) - b * (y * y) + a * b * (z * z) := by
-- proof
  simp [reducedNorm, QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk]; ring


/--
[mul_star_eq_algebraMap_reducedNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem mul_star_eq_algebraMap_reducedNorm
  [Field k]
  {a b : k}
  [Field k]
  {a b : k}
  {γ : ℍ[k, a, b]}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  γ * star γ = algebraMap k _ (reducedNorm a b γ) := by
-- proof
  cases γ with | mk r i j kk =>
  ext <;> simp [reducedNorm, QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk] <;> ring


/--
[star_mul_eq_algebraMap_reducedNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem star_mul_eq_algebraMap_reducedNorm
  [Field k]
  {a b : k}
  [Field k]
  {a b : k}
  {γ : ℍ[k, a, b]}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  star γ * γ = algebraMap k _ (reducedNorm a b γ) := by
-- proof
  cases γ with | mk r i j kk =>
  ext <;> simp [reducedNorm, QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk] <;> ring


/--
[isDivisionRing_iff_norm_anisotropic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem isDivisionRing_iff_norm_anisotropic
  [Field k]
  {a b : k}
  [Field k]
  {a b : k}
-- given
  (ha : a ≠ 0)
  (hb : b ≠ 0) :
-- imply
  (∀ γ : ℍ[k, a, b], reducedNorm a b γ = 0 → γ = 0) ↔ (∀ γ : ℍ[k, a, b], γ ≠ 0 → IsUnit γ) := by
-- upstream gap: legacy proof adaptation deferred (atlas-lean v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
  sorry
/--
[exists_tmul_inv_algebraMap](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem exists_tmul_inv_algebraMap
  [CommRing R]
  [IsDomain R]
  [Field K]
  [Algebra R K]
  [IsFractionRing R K]
  [AddCommGroup A]
  [Module R A]
  {x : A ⊗[R] K} :
-- imply
  ∃ (a : A) (s : nonZeroDivisors R), x = a ⊗ₜ[R] ((algebraMap R K) s)⁻¹ := by
-- upstream gap: legacy proof adaptation deferred (atlas-lean v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
  sorry
/--
[TensorProduct.exists_pure_tensor_fractionRing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem exists_pure_tensor_fractionRing
  [CommRing R]
  [IsDomain R]
  [Field K]
  [Algebra R K]
  [IsFractionRing R K]
  [AddCommGroup A]
  [Module R A]
  {x : A ⊗[R] K} :
-- imply
  ∃ a : A, ∃ b : K, x = a ⊗ₜ[R] b :=
-- proof
  let ⟨a, s, h⟩ := exists_tmul_inv_algebraMap (x := x)
  ⟨a, ((algebraMap R K) s)⁻¹, h⟩


/--
[TensorProduct.exists_pure_tensor_int_rat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismAlgebra.lean)
-/
@[path]
private theorem exists_pure_tensor_int_rat
  [AddCommGroup M]
  [Module ℤ M]
  {x : M ⊗[ℤ] ℚ} :
-- imply
  ∃ m : M, ∃ n : ℤ, n ≠ 0 ∧ x = m ⊗ₜ[ℤ] (n⁻¹ : ℚ) := by
-- proof
  obtain ⟨a, s, hs⟩ := exists_tmul_inv_algebraMap (x := x)
  exact ⟨a, ↑s, nonZeroDivisors.ne_zero s.2, by rw [hs]; congr 1⟩


-- created on 2026-10-23
