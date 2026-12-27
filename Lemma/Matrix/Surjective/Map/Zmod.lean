import Mathlib
import Initialize.Tactic.Attr.Basic
open Matrix Finset
open scoped MatrixGroups


/--
[ModularCurve_surjective_specialLinearGroup_map_zmod](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ModularCurve_surjective_specialLinearGroup_map_zmod.lean)
-/

private noncomputable def primeSel (c d : ℤ) : ℕ :=
  ∏ p ∈ c.natAbs.primeFactors, if p ∣ d.natAbs then 1 else p

private lemma natCast_dvd_int {p : ℕ} {z : ℤ} :
-- imply
  (p : ℤ) ∣ z ↔ p ∣ z.natAbs :=
-- proof
  Int.natCast_dvd

private lemma dvd_primeSel {c d : ℤ} {p : ℕ}
-- given
  (h_c : c ≠ 0) (h_p : p.Prime)
  (h_pc : (p : ℤ) ∣ c) (h_pd : ¬(p : ℤ) ∣ d) :
-- imply
  p ∣ primeSel c d := by
-- proof
  have hmem : p ∈ c.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h_p, natCast_dvd_int.mp h_pc, Int.natAbs_ne_zero.mpr h_c⟩
  have h := Finset.dvd_prod_of_mem (fun q : ℕ => if q ∣ d.natAbs then 1 else q) hmem
  simp only [ite_eq_right (fun hcontra => h_pd (natCast_dvd_int.mpr hcontra))] at h
  exact h

private lemma not_dvd_primeSel {c d : ℤ} {p : ℕ}
-- given
  (h_p : p.Prime) (h_pd : (p : ℤ) ∣ d) :
-- imply
  ¬p ∣ primeSel c d := by
-- proof
  intro hdvd
  obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime h_p).dvd_finsetProd_iff _ |>.mp hdvd
  if hqd : q ∣ d.natAbs then
    rw [ite_eq_left hqd] at hpq
    exact h_p.one_lt.ne' (Nat.dvd_one.mp hpq)
  else
    rw [ite_eq_right hqd] at hpq
    exact hqd ((Nat.prime_dvd_prime_iff_eq h_p (Nat.mem_primeFactors.mp hq).1).mp hpq ▸ natCast_dvd_int.mp h_pd)

private lemma exists_coprime_lift
  [NeZero (N : ℕ)]
  {c₀ d₀ : ℤ}
-- given
  (H : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ c₀ → (p : ℤ) ∣ d₀ → ¬(p : ℤ) ∣ (N : ℤ)) :
-- imply
  ∃ γ δ : ℤ, γ.gcd δ = 1 ∧
    (γ : ZMod N) = (c₀ : ZMod N) ∧ (δ : ZMod N) = (d₀ : ZMod N) := by
-- proof
  set γ : ℤ := if c₀ = 0 then (N : ℤ) else c₀ with hγ_def
  have hγ0 : γ ≠ 0 := by
    rw [hγ_def]
    split
    · exact_mod_cast NeZero.ne N
    · assumption
  have hγc : (γ : ZMod N) = (c₀ : ZMod N) := by
    rw [hγ_def]
    split
    · next h => simp [h]
    · rfl
  have Hγ : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ γ → (p : ℤ) ∣ d₀ → ¬(p : ℤ) ∣ (N : ℤ) := by
    intro p pp hpγ hpd
    refine H p pp ?_ hpd
    rw [hγ_def] at hpγ
    if h : c₀ = 0 then
      simp [h]
    else
      rwa [ite_eq_right h] at hpγ
  refine ⟨γ, d₀ + (primeSel γ d₀ : ℤ) * (N : ℤ), ?_, hγc, ?_⟩
  ·
    by_contra hne
    obtain ⟨p, pp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : (p : ℤ) ∣ γ :=
      natCast_dvd_int.mpr (hpdvd.trans (Nat.gcd_dvd_left _ _))
    have h2 : (p : ℤ) ∣ d₀ + (primeSel γ d₀ : ℤ) * (N : ℤ) :=
      natCast_dvd_int.mpr (hpdvd.trans (Nat.gcd_dvd_right _ _))
    if hpd : (p : ℤ) ∣ d₀ then
      have h3 : (p : ℤ) ∣ (primeSel γ d₀ : ℤ) * (N : ℤ) := by
        have := h2.sub hpd
        rwa [add_sub_cancel_left] at this
      have h3' : p ∣ primeSel γ d₀ * N := by
        have heq : (primeSel γ d₀ : ℤ) * (N : ℤ) = ((primeSel γ d₀ * N : ℕ) : ℤ) := by
          push_cast; ring
        rw [heq] at h3
        exact natCast_dvd_int.mp h3
      obtain h4 | h4 := (Nat.Prime.dvd_mul pp).mp h3'
      · exact not_dvd_primeSel pp hpd h4
      · exact Hγ p pp h1 hpd (natCast_dvd_int.mpr h4)
    else
      have h3 : (p : ℤ) ∣ (primeSel γ d₀ : ℤ) :=
        natCast_dvd_int.mpr (dvd_primeSel hγ0 pp h1 hpd)
      refine hpd ?_
      have := h2.sub (h3.mul_right (N : ℤ))
      rwa [add_sub_cancel_right] at this
  ·
    push_cast
    simp

private lemma exists_sl2_int_lift
  [NeZero (N : ℕ)]
  {a b c d : ZMod N}
-- given
  (h : a * d - b * c = 1) :
-- imply
  ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
    (α : ZMod N) = a ∧ (β : ZMod N) = b ∧ (γ : ZMod N) = c ∧ (δ : ZMod N) = d := by
-- proof
  set a₀ : ℤ := a.cast with ha₀
  set b₀ : ℤ := b.cast with hb₀
  set c₀ : ℤ := c.cast with hc₀
  set d₀ : ℤ := d.cast with hd₀
  have hcasta : ((a₀ : ℤ) : ZMod N) = a := a.intCast_zmod_cast
  have hcastb : ((b₀ : ℤ) : ZMod N) = b := b.intCast_zmod_cast
  have hcastc : ((c₀ : ℤ) : ZMod N) = c := c.intCast_zmod_cast
  have hcastd : ((d₀ : ℤ) : ZMod N) = d := d.intCast_zmod_cast
  have hdvd : (N : ℤ) ∣ a₀ * d₀ - b₀ * c₀ - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcasta, hcastb, hcastc, hcastd]
    rwa [sub_eq_zero]
  have H : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ c₀ → (p : ℤ) ∣ d₀ → ¬(p : ℤ) ∣ (N : ℤ) := by
    intro p pp hpc hpd hpN
    have hone : (p : ℤ) ∣ 1 := by
      have h1 : (p : ℤ) ∣ a₀ * d₀ - b₀ * c₀ - 1 := hpN.trans hdvd
      have h2 : (p : ℤ) ∣ a₀ * d₀ := hpd.mul_left a₀
      have h3 : (p : ℤ) ∣ b₀ * c₀ := hpc.mul_left b₀
      have key : (1 : ℤ) = a₀ * d₀ - b₀ * c₀ - (a₀ * d₀ - b₀ * c₀ - 1) := by ring
      rw [key]
      exact (h2.sub h3).sub h1
    refine pp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast hone))
  obtain ⟨γ, δ, hγδ, hγ, hδ⟩ := exists_coprime_lift H
  rw [hcastc] at hγ
  rw [hcastd] at hδ
  set α₀ : ℤ := Int.gcdB γ δ with hα₀
  set β₀ : ℤ := -Int.gcdA γ δ with hβ₀
  have hdet₀ : α₀ * δ - β₀ * γ = 1 := by
    have hbez := Int.gcd_eq_gcd_ab γ δ
    rw [hγδ] at hbez
    push_cast at hbez
    rw [hα₀, hβ₀]
    linear_combination -hbez
  have hdet₀' : (α₀ : ZMod N) * d - (β₀ : ZMod N) * c = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod N)) hdet₀
    push_cast at this
    rwa [hγ, hδ] at this
  set lam : ZMod N := b * (α₀ : ZMod N) - a * (β₀ : ZMod N) with hlam
  set l : ℤ := lam.cast with hl
  have hcastl : ((l : ℤ) : ZMod N) = lam := lam.intCast_zmod_cast
  refine ⟨α₀ + l * γ, β₀ + l * δ, γ, δ, ?_, ?_, ?_, hγ, hδ⟩
  · linear_combination hdet₀
  ·
    push_cast
    rw [hcastl, hγ, hlam]
    linear_combination -(α₀ : ZMod N) * h + a * hdet₀'
  ·
    push_cast
    rw [hcastl, hδ, hlam]
    linear_combination -(β₀ : ZMod N) * h + b * hdet₀'


open scoped MatrixGroups
@[path]
private lemma main
  [NeZero (N : ℕ)] :
-- imply
  Function.Surjective
    (Matrix.SpecialLinearGroup.map (n :=
  Fin 2) (Int.castRingHom (ZMod N))) := by
-- proof
    intro M
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have hM := M.prop
      rwa [Matrix.det_fin_two] at hM
    obtain ⟨α, β, γ, δ, h1, ha, hb, hc, hd⟩ := exists_sl2_int_lift hdet
    refine ⟨⟨!![α, β; γ, δ], by rw [Matrix.det_fin_two_of]; apply h1⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simpa [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
        using ‹_›


-- created on 2026-10-23
-- updated on 2026-12-27
