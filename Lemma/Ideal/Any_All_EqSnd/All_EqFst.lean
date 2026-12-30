import Mathlib
import Initialize.Tactic.Attr.Basic


/--
[AlgHom_exists_cotangent_linearMap_of_fst_eq](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgHom_exists_cotangent_linearMap_of_fst_eq.lean)
-/
@[path]
private lemma main
  {𝒪 : Type u} [CommRing 𝒪]
  {R : Type v} [CommRing R] [Algebra 𝒪 R]
  {h₀ : R →ₐ[𝒪] 𝒪}
  {N : Type x} [AddCommGroup N] [Module 𝒪 N] [Module 𝒪ᵐᵒᵖ N] [IsCentralScalar 𝒪 N]
  {ψ : R →ₐ[𝒪] TrivSqZeroExt 𝒪 N}
-- given
  (h₁ : ∀ r : R, (ψ r).fst = h₀ r) :
-- imply
  ∃ f : (RingHom.ker h₀).Cotangent →ₗ[𝒪] N,
      ∀ a : RingHom.ker h₀, (ψ (a : R)).snd = f ((RingHom.ker h₀).toCotangent a) := by
-- proof
  let g : RingHom.ker h₀ →ₗ[𝒪] N :=
    { toFun := fun a => (ψ (a : R)).snd
      map_add' := fun a b => by
        simp only [Submodule.coe_add, map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c a => by
        simp only [Submodule.coe_smul_of_tower, map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply] }

  have hg : ∀ x y : RingHom.ker h₀, g (x * y) = 0 := fun x y => by
    show (ψ ((x * y : RingHom.ker h₀) : R)).snd = 0
    have hxy : ((x * y : RingHom.ker h₀) : R) = (x : R) * (y : R) := rfl
    rw [hxy, map_mul, TrivSqZeroExt.snd_mul, h₁, h₁, RingHom.mem_ker.mp x.2, RingHom.mem_ker.mp y.2,
      MulOpposite.op_zero, zero_smul, zero_smul, add_zero]
  exact ⟨Ideal.Cotangent.lift g hg, fun a => (Ideal.Cotangent.lift_toCotangent g hg a).symm⟩


-- created on 2026-10-05
-- updated on 2026-12-30
