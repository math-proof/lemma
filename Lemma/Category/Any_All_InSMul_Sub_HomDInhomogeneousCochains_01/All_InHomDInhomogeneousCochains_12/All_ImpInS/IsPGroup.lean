import Mathlib
import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open CategoryTheory groupCohomology


/--
[groupCohomology_exists_pow_smul_sub_d_mem_of_isPGroup_of_d_mem](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_groupCohomology_exists_pow_smul_sub_d_mem_of_isPGroup_of_d_mem.lean)
-/
@[path]
private lemma main
  [Group G] [Finite G]
  {p : ℕ} [Fact p.Prime]
  {A : Rep.{0} ℤ G}
  {W : AddSubgroup A} [W.FiniteIndex]
  {ν : (Fin 1 → G) → A}
-- given
  (h₀ : IsPGroup p G)
  (h₁ : ∀ (g : G) (a : A), a ∈ W → A.ρ g a ∈ W)
  (h₂ : ∀ g : Fin 2 → G, ((inhomogeneousCochains A).d 1 2).hom ν g ∈ W) :
-- imply
  ∃ (m : (Fin 0 → G) → A) (k : ℕ),
      ∀ g : Fin 1 → G, (p ^ k : ℤ) • (ν g - ((inhomogeneousCochains A).d 0 1).hom m g) ∈ W := by
-- proof
  classical
    have hW := h₁
    let : Fintype G := Fintype.ofFinite G
    have hp : p.Prime := Fact.out
    let c : G → (Fin 1 → G) := fun g _ => g
    have hc : ∀ t : Fin 1 → G, t = c t[0] := fun t => funext fun i => by
      change t[i] = t[0]
      rw [Subsingleton.elim i 0]
      rfl
    have hν₁ : ∀ g : G, (cochainsIso₁ A).hom ν g = ν (c g) := fun g => rfl
    have hcoc : ∀ g h : G, A.ρ g (ν (c h)) - ν (c (g * h)) + ν (c g) ∈ W := by
      intro g h
      have e := congrArg ModuleCat.Hom.hom (groupCohomology.comp_d₁₂_eq A)
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at e
      have e' := congrFun (DFunLike.congr_fun e ν) (g, h)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, d₁₂_hom_apply, hν₁, hν₁, hν₁] at e'
      rw [e']
      exact h₂ _
    let s : A := ∑ h : G, ν (c h)
    have hsum : ∀ g : G, (Fintype.card G : ℤ) • ν (c g) + (Rep.ρ A g s - s) ∈ W := by
      intro g
      have h1 : ∑ h : G, (A.ρ g (ν (c h)) - ν (c (g * h)) + ν (c g)) ∈ W :=
        W.sum_mem fun h _ => hcoc g h
      have h2 : ∑ h : G, ν (c (g * h)) = s := Equiv.sum_comp (Equiv.mulLeft g) (fun h => ν (c h))
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, h2, Finset.sum_const, Finset.card_univ,
        ← natCast_zsmul] at h1
      convert h1 using 1
      abel
    have hd0 : ∀ (x : A) (t : Fin 1 → G),
        ((inhomogeneousCochains A).d 0 1).hom ((cochainsIso₀ A).inv x) t = A.ρ t[0] x - x := by
      intro x t
      rw [groupCohomology.eq_d₀₁_comp_inv_apply A x]
      show (d₀₁ A).hom x t[0] = _
      rw [d₀₁_hom_apply]
    obtain ⟨a, ha⟩ := h₀.exists_card_eq
    rw [Nat.card_eq_fintype_card] at ha
    have hidx0 : W.index ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
    obtain ⟨k, n', hn', hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hidx0 p hp.one_lt.ne'
    have hcop : IsCoprime ((p ^ a : ℕ) : ℤ) (n' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hn'))
    obtain ⟨u, v, huv⟩ := hcop
    have hidx : ∀ x : A, (W.index : ℤ) • x ∈ W := fun x => by
      rw [natCast_zsmul]; exact W.nsmul_index_mem x
    refine ⟨(cochainsIso₀ A).inv (-(u • s)), k, fun t => ?_⟩
    rw [hd0, hc t]
    set g := t[0]
    have hx : A.ρ g (-(u • s)) - -(u • s) = -(u • (Rep.ρ A g s - s)) := by
      simp only [map_neg, map_zsmul]
      rw [sub_neg_eq_add, zsmul_sub, neg_sub, sub_eq_add_neg, add_comm]
    have key : (p ^ k : ℤ) • ν (c g) =
        (u * (p : ℤ) ^ k * (Fintype.card G : ℤ) + v * (W.index : ℤ)) • ν (c g) := by
      rw [ha, hn]
      push_cast at huv ⊢
      congr 1
      linear_combination -(p : ℤ) ^ k * huv
    have hfin : (p ^ k : ℤ) • (ν (c g) - (A.ρ g (-(u • s)) - -(u • s))) =
        (u * p ^ k) • ((Fintype.card G : ℤ) • ν (c g) + (Rep.ρ A g s - s)) + v • ((W.index : ℤ) • ν (c g)) := by
      rw [hx, sub_neg_eq_add]
      have hdist : (p ^ k : ℤ) • (ν (c g) + u • (Rep.ρ A g s - s)) =
          (p ^ k : ℤ) • ν (c g) + ((p : ℤ) ^ k * u) • (Rep.ρ A g s - s) := by
        rw [zsmul_add, smul_smul]
      rw [hdist, key, add_zsmul, zsmul_add, smul_smul, smul_smul]
      simp [mul_comm, mul_assoc, add_comm, add_left_comm]
    show (p ^ k : ℤ) • (ν (c g) - (A.ρ (c g 0) (-(u • s)) - -(u • s))) ∈ W
    rw [show c g 0 = g from rfl, hfin]
    exact W.add_mem (W.zsmul_mem (hsum g) _) (W.zsmul_mem (hidx _) _)


-- created on 2026-10-23
-- updated on 2026-12-17
