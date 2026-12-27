import Mathlib
import Initialize.Tactic.Attr.Basic
import Lemma.Scheme.TwoChartIntegralModel
open Polynomial AlgebraicCurve.TwoChartIntegralModel Algebra Matrix


private lemma discr_smul_coord_mem_bot
  {A K L : Type u} [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  {B : PowerBasis K L} {z : L}
-- given
  (h₀ : ∀ x : K, IsIntegral A x → x ∈ (⊥ : Subalgebra A K))
  (h₁ : IsIntegral A B.gen) (h₂ : IsIntegral A z) (i : Fin B.dim) :
-- imply
  discr K B.basis • B.basis.equivFun z i ∈ (⊥ : Subalgebra A K) := by
-- proof
  classical
  have hinv : IsUnit (Matrix.det (traceMatrix K B.basis)) := by
    simpa [← discr_def] using discr_isUnit_of_basis _ B.basis
  have H :
    Matrix.det (traceMatrix K B.basis) • traceMatrix K B.basis *ᵥ B.basis.equivFun z =
      (traceMatrix K B.basis).det • fun i => trace K L (z * B.basis i) := by
    congr; exact traceMatrix_of_basis_mulVec _ _
  have cramer := mulVec_cramer (traceMatrix K B.basis) fun i => trace K L (z * B.basis i)
  rw [← H, ← mulVec_smul] at cramer
  replace cramer := congr_arg (mulVec (traceMatrix K B.basis)⁻¹) cramer
  rw [mulVec_mulVec, nonsing_inv_mul _ hinv, mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec,
    one_mulVec] at cramer
  rw [discr_def, ← Pi.smul_apply, ← congr_fun cramer i, cramer_apply, det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun j _ => ?_) _
  if hji : j = i then
    simp only [updateCol_apply, hji, PowerBasis.coe_basis]
    exact h₀ _ (isIntegral_trace (h₂.mul <| h₁.pow _))
  else
    simp only [updateCol_apply, hji, PowerBasis.coe_basis]
    exact h₀ _ (isIntegral_trace <| (h₁.pow _).mul (h₁.pow _))
private lemma mem_bot_of_isIntegral_chartAlg
  {R F : Type u} [CommRing R] [Field F] [Algebra R F]
  {S : Set F} {x : F}
-- given
  (h₀ : IsIntegral (chartAlg R F S) x) :
-- imply
  x ∈ (⊥ : Subalgebra (chartAlg R F S) F) := by
-- proof
  let : Algebra (Algebra.adjoin R S) (chartAlg R F S) := (Subalgebra.inclusion (adjoin_le_chartAlg R F S)).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin R S) (chartAlg R F S) F := IsScalarTower.of_algebraMap_eq (fun y => rfl)
  have : Algebra.IsIntegral (Algebra.adjoin R S) (chartAlg R F S) := ⟨fun y =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin R S) (chartAlg R F S) F) Subtype.val_injective).mp y.2⟩
  have : IsIntegral (Algebra.adjoin R S) x := isIntegral_trans x h₀
  exact ⟨⟨x, this⟩, rfl⟩

/--
[AlgebraicCurve_TwoChartIntegralModel_mem_chartAlg_image_iff_exists_eq_sum_mul_pow_of_powerBasis_of_isUnit_discr](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicCurve_TwoChartIntegralModel_mem_chartAlg_image_iff_exists_eq_sum_mul_pow_of_powerBasis_of_isUnit_discr.lean)
-/
@[path]
private lemma main
  {R F F' : Type u} [CommRing R] [Field F] [Field F'] [Algebra R F] [Algebra F F'] [Algebra R F'] [IsScalarTower R F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
  {B : PowerBasis F F'}
  {S : Set F}
-- given
  (h₀ : IsIntegral R B.gen)
  (h₁ : ∃ d : Rˣ, algebraMap R F (d : R) = Algebra.discr F (fun i : Fin B.dim => B.gen ^ (i : ℕ))) :
-- imply
  (∀ x : F', x ∈ chartAlg R F' (algebraMap F F' '' S) ↔
        ∃ b : Fin B.dim → ↥(chartAlg R F S), x = ∑ i, algebraMap F F' (b i : F) * B.gen ^ (i : ℕ)) ∧
    (∀ b b' : Fin B.dim → ↥(chartAlg R F S),
        (∑ i, algebraMap F F' (b i : F) * B.gen ^ (i : ℕ)) = ∑ i, algebraMap F F' (b' i : F) * B.gen ^ (i : ℕ) → b = b') := by
-- proof
  classical
    obtain ⟨d, hd⟩ := h₁
    have hdisc' : algebraMap R F (d : R) = Algebra.discr F B.basis := by rw [hd, PowerBasis.coe_basis]
    have hsum : ∀ c : Fin B.dim → F, (∑ i, algebraMap F F' (c i) * B.gen ^ (i : ℕ)) = ∑ i, c i • B.basis i := by
      intro c; refine Finset.sum_congr rfl fun i _ => ?_; rw [Algebra.smul_def, PowerBasis.coe_basis]
    have hmapS : ∀ y : F, y ∈ chartAlg R F S → algebraMap F F' y ∈ chartAlg R F' (algebraMap F F' '' S) := by
      intro y hy
      rw [mem_chartAlg_iff] at hy ⊢
      have hle : (Algebra.adjoin R S).map (IsScalarTower.toAlgHom R F F') ≤ Algebra.adjoin R (algebraMap F F' '' S) := by
        rw [AlgHom.map_adjoin]; rfl
      have h1 : IsIntegral ((Algebra.adjoin R S).map (IsScalarTower.toAlgHom R F F')) (algebraMap F F' y) :=
        hy.map_of_comp_eq (((IsScalarTower.toAlgHom R F F').subalgebraMap (Algebra.adjoin R S)).toRingHom)
          (algebraMap F F') (by ext; rfl)
      refine h1.map_of_comp_eq (Subalgebra.inclusion hle).toRingHom (RingHom.id F') (by ext; rfl)
    have h₀' : B.gen ∈ chartAlg R F' (algebraMap F F' '' S) := by
      rw [mem_chartAlg_iff]; apply h₀.tower_top
    refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, ?_⟩
    ·
      rw [mem_chartAlg_iff] at hx
      have hRS : Algebra.adjoin R (algebraMap F F' '' S) ≤ (chartAlg R F' (algebraMap F F' '' S)).restrictScalars R := by
        rw [Algebra.adjoin_le_iff]; intro y hy; exact subset_chartAlg R F' _ hy
      have hxB : IsIntegral (chartAlg R F S) x := by
        have hle : Algebra.adjoin R (algebraMap F F' '' S) ≤ (⊥ : Subalgebra (chartAlg R F S) F').restrictScalars R := by
          rw [Algebra.adjoin_le_iff]
          rintro _ ⟨s, hs, rfl⟩
          rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, Algebra.mem_bot]
          exact ⟨⟨s, subset_chartAlg R F S hs⟩, (IsScalarTower.algebraMap_apply (chartAlg R F S) F F' _).symm⟩
        have h1 : IsIntegral ((⊥ : Subalgebra (chartAlg R F S) F').restrictScalars R) x :=
          hx.map_of_comp_eq (Subalgebra.inclusion hle).toRingHom (RingHom.id F') (by ext; rfl)
        have h2 : IsIntegral (⊥ : Subalgebra (chartAlg R F S) F') x := h1
        have : Algebra.IsIntegral (chartAlg R F S) (⊥ : Subalgebra (chartAlg R F S) F') :=
          ⟨fun y => by
            obtain ⟨r, hr⟩ := Algebra.mem_bot.mp y.2
            have hy : IsIntegral (chartAlg R F S) ((⊥ : Subalgebra (chartAlg R F S) F').val y) := by
              show IsIntegral (chartAlg R F S) (y : F')
              rw [← hr]; apply isIntegral_algebraMap
            refine (isIntegral_algHom_iff (⊥ : Subalgebra (chartAlg R F S) F').val Subtype.val_injective).mp hy⟩
        have : IsScalarTower (chartAlg R F S) (⊥ : Subalgebra (chartAlg R F S) F') F' := IsScalarTower.subalgebra' _ _ _ _
        exact isIntegral_trans x h2
      have h₀B : IsIntegral (chartAlg R F S) B.gen := h₀.tower_top
      refine ⟨fun i => ⟨B.basis.equivFun x i, ?_⟩, ?_⟩
      ·
        have hmem := discr_smul_coord_mem_bot (fun x hx => mem_bot_of_isIntegral_chartAlg (S := S) (x := x) hx) h₀B hxB i
        rw [← hdisc', Algebra.mem_bot] at hmem
        obtain ⟨r, hr⟩ := hmem
        have : B.basis.equivFun x i = algebraMap R F ((d⁻¹ : Rˣ) : R) * (r : F) := by
          have e : (r : F) = algebraMap R F (d : R) * B.basis.equivFun x i := by
            have := hr; rwa [smul_eq_mul] at this
          rw [e, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
        rw [this]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) r.2
      ·
        rw [hsum]
        exact (B.basis.sum_equivFun x).symm
    ·
      rintro ⟨b, rfl⟩
      refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hmapS _ (b i).2) (Subalgebra.pow_mem _ h₀' _)
    ·
      intro b b' h
      rw [hsum, hsum] at h
      have hc : (fun i => (b i : F)) = fun i => (b' i : F) := by
        have := B.basis.repr_sum_self (fun i => (b i : F))
        have h' := B.basis.repr_sum_self (fun i => (b' i : F))
        rw [h] at this
        exact (this.symm.trans h')
      funext i; exact Subtype.ext (congr_fun hc i)


-- created on 2026-10-23
-- updated on 2026-12-17
