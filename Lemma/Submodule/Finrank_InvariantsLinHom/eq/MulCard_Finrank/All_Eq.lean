import Mathlib
import Initialize.Tactic.Attr.Basic
open Module
open scoped IntermediateField Pointwise


/--
[Representation_finrank_invariants_linHom_of_basis_regular](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Representation_finrank_invariants_linHom_of_basis_regular.lean)
-/
@[path]
private lemma main
  [Field k] [Group Δ] [Fintype Δ] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup VR] [Module k VR] [Fintype ι]
  {N : Representation k Δ V}
  {R : Representation k Δ VR}
  {b : Module.Basis (Δ × ι) k VR}
-- given
  (h_b : ∀ (d e : Δ) (i : ι), R d (b (e, i)) = b (d * e, i)) :
-- imply
  finrank k (N.linHom R).invariants = Fintype.card ι * finrank k V := by
-- proof
  classical
    have hmem : ∀ φ : V →ₗ[k] VR, φ ∈ (N.linHom R).invariants ↔ ∀ (g : Δ) (v : V), φ (N g v) = R g (φ v) := by
      intro φ
      rw [Representation.mem_invariants]
      constructor
      ·
        intro h g v
        have := LinearMap.congr_fun (h g) (N g v)
        simp only [Representation.linHom_apply, LinearMap.coe_comp, Function.comp_apply] at this
        rw [← this, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      ·
        intro h g
        apply LinearMap.ext
        intro v
        simp only [Representation.linHom_apply, LinearMap.coe_comp, Function.comp_apply]
        rw [h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have hcoord : ∀ (δ : Δ) (i : ι) (w : VR), b.coord (1, i) (R δ⁻¹ w) = b.repr w (δ, i) := by
      intro δ i
      suffices h : b.coord (1, i) ∘ₗ R δ⁻¹ = b.coord (δ, i) from fun w => LinearMap.congr_fun h w
      apply b.ext
      rintro ⟨e, j⟩
      simp only [LinearMap.coe_comp, Function.comp_apply, h_b, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Prod.mk.injEq]
      if h : e = δ ∧ j = i then
        obtain ⟨rfl, rfl⟩ := h
        simp
      else
        rw [ite_eq_right, ite_eq_right h]
        rintro ⟨h1, h2⟩
        apply h
        refine ⟨?_, h2⟩
        have := congrArg (fun x => δ * x) h1
        simpa using this
    let ψ (lam : ι → Module.Dual k V) : V →ₗ[k] VR :=
      ∑ δ : Δ, ∑ i : ι, (LinearMap.toSpanSingleton k VR (b (δ, i))) ∘ₗ lam i ∘ₗ N δ⁻¹
    have hψ_apply : ∀ lam v, ψ lam v = ∑ δ : Δ, ∑ i : ι, lam i (N δ⁻¹ v) • b (δ, i) := by
      intro lam v
      simp [ψ, LinearMap.sum_apply]
    have hψ_mem : ∀ lam, ψ lam ∈ (N.linHom R).invariants := by
      intro lam
      rw [hmem]
      intro g v
      rw [hψ_apply, hψ_apply, map_sum]
      simp only [map_sum, map_smul, h_b]
      rw [← Equiv.sum_comp (Equiv.mulLeft g)]
      refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Equiv.coe_mulLeft, mul_inv_rev]
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    let e : (N.linHom R).invariants ≃ₗ[k] (ι → Module.Dual k V) :=
      { toFun := fun φ i => b.coord (1, i) ∘ₗ (φ : V →ₗ[k] VR)
        map_add' := fun _ _ => by
          funext i
          rw [Submodule.coe_add, LinearMap.comp_add]
          rfl
        map_smul' := fun _ _ => by
          funext i
          rw [Submodule.coe_smul, LinearMap.comp_smul, RingHom.id_apply]
          rfl
        invFun := fun lam => ⟨ψ lam, hψ_mem lam⟩
        left_inv := fun φ => by
          apply Subtype.ext
          apply LinearMap.ext
          intro v
          show ψ (fun i => b.coord (1, i) ∘ₗ (φ : V →ₗ[k] VR)) v = (φ : V →ₗ[k] VR) v
          rw [hψ_apply]
          simp only [LinearMap.coe_comp, Function.comp_apply]
          have hφ := (hmem _).mp φ.2
          simp only [hφ, hcoord]
          have hsum := b.sum_repr ((φ : V →ₗ[k] VR) v)
          rwa [Fintype.sum_prod_type] at hsum
        right_inv := fun lam => by
          funext j
          apply LinearMap.ext
          intro v
          show b.coord (1, j) (ψ lam v) = lam j v
          rw [hψ_apply, map_sum, Finset.sum_eq_single (1 : Δ)]
          ·
            rw [map_sum, Finset.sum_eq_single j]
            · simp
            ·
              intro i _ hij
              simp [hij]
            ·
              intro h; exact absurd (Finset.mem_univ j) h
          ·
            intro δ _ hδ
            rw [map_sum]
            apply Finset.sum_eq_zero
            intro i _
            simp [hδ]
          ·
            intro h; exact absurd (Finset.mem_univ (1 : Δ)) h }
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Subspace.dual_finrank_eq]


-- created on 2026-10-23
