import Initialize.Tactic.Attr.Basic


/--
[ModularCurve_atP_toric_exclusion](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ModularCurve_atP_toric_exclusion.lean)
-/
@[path]
private lemma main
  [Group G] [AddCommGroup J] [DistribMulAction G J] [Field k] [AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V]
  {I : Subgroup G}
  {n : G → ℕ}
  {W : AddSubgroup J}
  {ι : V →+ J}
-- given
  (h₀ : ∀ σ ∈ I, ∀ x ∈ W, σ • x = n σ • x)
  (h₁ : Function.Injective ι)
  (h₂ : ∀ (g : G) (v : V), ι (g • v) = g • ι v)
  (h₃ : ∀ v : V, ι v ∈ W)
  (h₄ : Module.finrank k V = 2)
  (h₅ : ∀ σ ∈ I, LinearMap.det (DistribSMul.toLinearMap k V σ) = (n σ : k))
  (h₆ : ∀ σ ∈ I, (n σ : k) ≠ 0)
  (h₇ : ∃ σ ∈ I, (n σ : k) ≠ 1) :
-- imply
  False := by
-- proof
  obtain ⟨σ, hσ, hne⟩ := h₇
  apply hne

  have hscalar : ∀ v : V, σ • v = n σ • v := fun v => by
    apply h₁; rw [h₂, map_nsmul]; exact h₀ σ hσ (ι v) (h₃ v)
  set A := DistribSMul.toLinearMap k V σ
  have hAap : ∀ v : V, A v = σ • v := fun v => rfl
  have hsc : ∀ v : V, A v = (n σ : k) • v := fun v => by
    rw [hAap v, hscalar v, Nat.cast_smul_eq_nsmul]
  have hAeq : A = (n σ : k) • (LinearMap.id : V →ₗ[k] V) := by ext v; simp [hsc v]
  have h : (n σ : k) = (n σ : k) ^ 2 := by
    calc (n σ : k) = LinearMap.det A := (h₅ σ hσ).symm
      _ = (n σ : k) ^ Module.finrank k V * LinearMap.det (LinearMap.id : V →ₗ[k] V) := by
          rw [hAeq, LinearMap.det_smul]
      _ = (n σ : k) ^ 2 := by rw [h₄, LinearMap.det_id, mul_one]
  have hfactor : (n σ : k) * ((n σ : k) - 1) = 0 := by ring_nf; linear_combination -h
  rcases mul_eq_zero.mp hfactor with h0 | h1
  · exact absurd h0 (h₆ σ hσ)
  · exact sub_eq_zero.mp h1


-- created on 2026-10-05
-- updated on 2027-01-01
