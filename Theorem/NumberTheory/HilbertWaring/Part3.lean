module
import all Def.NumberTheory.HilbertWaring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Def.Combinatorics.Schnirelmann
public import Lemma.Finset.Schnirelmann
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic
public import Def.NumberTheory.HilbertWaring.Part4


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/HilbertWaring.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
/-!
# Hilbert–Waring theorem

This file proves the Hilbert–Waring theorem by Linnik's elementary method. It develops
divisor-counting estimates and an inductive mean-value bound for polynomial Weyl sums, then
combines them with Schnirelmann's sumset inequality to obtain a finite additive basis of power sums.
-/
namespace MathlibExt.NumberTheory.HilbertWaringWanted

open Finset

open scoped Pointwise

private theorem hw_card_fin_filter_modeq_le (b r v : ℕ) (hr : 0 < r) :
    #{x ∈ (Finset.univ : Finset (Fin b)) | x.val ≡ v [MOD r]} ≤ b / r + 1 := by
  have heq :
      #{x ∈ (Finset.univ : Finset (Fin b)) | x.val ≡ v [MOD r]} =
        #{x ∈ Finset.range b | x ≡ v [MOD r]} := by
    apply Finset.card_bij (fun x _ ↦ x.val)
    · simp
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro x hx
      simp only [mem_filter, mem_range] at hx
      exact ⟨⟨x, hx.1⟩, by simp [hx.2]⟩
  rw [heq, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card b hr v]
  split <;> omega

private theorem hw_pairFiber_card_le (M : ℕ) {h₁ h₂ n : ℤ} (hh₂ : h₂ ≠ 0) :
    #(hwPairFiber M h₁ h₂ n) ≤
      (2 * M + 1) / (h₂.natAbs / h₂.gcd h₁) + 1 := by
  let d := h₂.natAbs
  let g := d.gcd h₁.natAbs
  let r := d / g
  have hd : 0 < d := Int.natAbs_pos.mpr hh₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hgd : g ∣ d := by
    dsimp [g, d]
    exact Nat.gcd_dvd_left _ _
  have hgle : g ≤ d := Nat.le_of_dvd hd hgd
  have hr : 0 < r := Nat.div_pos hgle hg
  by_cases hS : (hwPairFiber M h₁ h₂ n).Nonempty
  · let w := hS.choose
    have hw := hS.choose_spec
    have hproj : Set.InjOn Prod.fst {x | x ∈ hwPairFiber M h₁ h₂ n} := by
      intro x hx y hy hxy
      apply Prod.ext hxy
      have hx' : h₁ * hwCentered M x.1 + h₂ * hwCentered M x.2 = n := by
        simpa [hwPairFiber] using hx
      have hy' : h₁ * hwCentered M y.1 + h₂ * hwCentered M y.2 = n := by
        simpa [hwPairFiber] using hy
      rw [hxy] at hx'
      have hm : h₂ * hwCentered M x.2 = h₂ * hwCentered M y.2 := by
        linarith [hy']
      have hc := Int.eq_of_mul_eq_mul_left hh₂ hm
      apply Fin.ext
      dsimp [hwCentered] at hc
      omega
    have hcard : #(hwPairFiber M h₁ h₂ n) =
        #((hwPairFiber M h₁ h₂ n).image Prod.fst) := by
      exact (card_image_iff.mpr hproj).symm
    have hsub : (hwPairFiber M h₁ h₂ n).image Prod.fst ⊆
        (Finset.univ.filter fun x : Fin (2 * M + 1) ↦ x.val ≡ w.1.val [MOD r]) := by
      intro x hx
      rcases mem_image.mp hx with ⟨z, hz, rfl⟩
      simp only [hwPairFiber, mem_filter, mem_univ, true_and] at hz hw
      change h₁ * hwCentered M w.1 + h₂ * hwCentered M w.2 = n at hw
      simp only [mem_filter, mem_univ, true_and]
      have hmul : h₁ * hwCentered M z.1 ≡ h₁ * hwCentered M w.1 [ZMOD (d : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have heq : h₁ * hwCentered M w.1 - h₁ * hwCentered M z.1 =
            h₂ * (hwCentered M z.2 - hwCentered M w.2) := by
          linear_combination hw - hz
        rw [heq]
        exact dvd_mul_of_dvd_left (by simp [d]) _
      have hcancel := Int.ModEq.cancel_left_div_gcd (m := (d : ℤ))
        (a := hwCentered M z.1) (b := hwCentered M w.1) (c := h₁)
        (by exact_mod_cast hd) (by simpa [mul_comm] using hmul)
      have hmod : hwCentered M z.1 ≡ hwCentered M w.1 [ZMOD (r : ℤ)] := by
        simpa [r, d, g, Int.gcd_eq_natAbs, Int.natCast_ediv,
          Int.natCast_natAbs, Int.natAbs_abs] using hcancel
      have hmod' : (z.1.val : ℤ) ≡ w.1.val [ZMOD (r : ℤ)] := by
        simpa [hwCentered] using hmod.add_right (M : ℤ)
      exact Int.natCast_modEq_iff.mp hmod'
    rw [hcard]
    exact (card_le_card hsub).trans (hw_card_fin_filter_modeq_le _ _ _ hr)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, card_empty]
    exact Nat.zero_le _

private theorem hw_pairFiber_card_mul_le (M : ℕ) {h₁ h₂ n : ℤ} (hh₂ : h₂ ≠ 0)
    (hh₂M : h₂.natAbs ≤ M) :
    #(hwPairFiber M h₁ h₂ n) * h₂.natAbs ≤
      4 * (M + 1) * h₂.gcd h₁ := by
  let d := h₂.natAbs
  let g := d.gcd h₁.natAbs
  let r := d / g
  have hd : 0 < d := Int.natAbs_pos.mpr hh₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have hdr : r * g = d := by
    rw [mul_comm, Nat.mul_div_cancel' hgd]
  have hrle : r ≤ M := (Nat.div_le_self _ _).trans hh₂M
  have hdiv := Nat.div_mul_le_self (2 * M + 1) r
  have hcard := hw_pairFiber_card_le M (h₁ := h₁) (n := n) hh₂
  change #(hwPairFiber M h₁ h₂ n) * d ≤ 4 * (M + 1) * g
  change #(hwPairFiber M h₁ h₂ n) ≤ (2 * M + 1) / r + 1 at hcard
  nlinarith

private theorem hw_pairFiber_swap (M : ℕ) (h₁ h₂ n : ℤ) :
    #(hwPairFiber M h₁ h₂ n) = #(hwPairFiber M h₂ h₁ n) := by
  apply Finset.card_bij (fun p _ ↦ (p.2, p.1))
  · intro p hp
    simp only [hwPairFiber, mem_filter, mem_univ, true_and] at hp ⊢
    linarith
  · intro p hp q hq hpq
    exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
  · intro p hp
    refine ⟨(p.2, p.1), ?_, by simp⟩
    simp only [hwPairFiber, mem_filter, mem_univ, true_and] at hp ⊢
    linarith

private theorem hw_pairFiber_card_mul_max_le (M : ℕ) {h₁ h₂ n : ℤ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hh₁M : h₁.natAbs ≤ M) (hh₂M : h₂.natAbs ≤ M) :
    #(hwPairFiber M h₁ h₂ n) * max h₁.natAbs h₂.natAbs ≤
      4 * (M + 1) * h₁.gcd h₂ := by
  rcases max_choice h₁.natAbs h₂.natAbs with h | h
  · rw [h, hw_pairFiber_swap]
    simpa [Int.gcd_comm] using
      hw_pairFiber_card_mul_le M (h₁ := h₂) (h₂ := h₁) (n := n) hh₁ hh₁M
  · rw [h]
    simpa [Int.gcd_comm] using
      hw_pairFiber_card_mul_le M (h₁ := h₁) (h₂ := h₂) (n := n) hh₂ hh₂M

private theorem hw_signedVal_natAbs_le (H : ℕ) (h : hwSigned H) :
    (hwSignedVal H h).natAbs ≤ H := by
  rw [hw_signedVal_natAbs]
  omega

private theorem hw_gcd_dvd_natAbs_of_pairFiber_nonempty (M : ℕ) {h₁ h₂ n : ℤ}
    (h : (hwPairFiber M h₁ h₂ n).Nonempty) : h₁.gcd h₂ ∣ n.natAbs := by
  obtain ⟨p, hp⟩ := h
  simp only [hwPairFiber, mem_filter, mem_univ, true_and] at hp
  rw [← Int.natCast_dvd]
  rw [← hp]
  exact Int.dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left h₁ h₂) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right h₁ h₂) _)

lemma hw_pairFiber_card_real_le (H M : ℕ) (hHM : H ≤ M)
    (h₁ h₂ : hwSigned H) (n : ℤ) :
    (#(hwPairFiber M (hwSignedVal H h₁) (hwSignedVal H h₂) n) : ℝ) ≤
      4 * (M + 1) *
        (if (h₁.2.val + 1).gcd (h₂.2.val + 1) ∣ n.natAbs then
          ((h₁.2.val + 1).gcd (h₂.2.val + 1) : ℝ) /
            max (h₁.2.val + 1) (h₂.2.val + 1) else 0) := by
  let a := hwSignedVal H h₁
  let b := hwSignedVal H h₂
  have ha0 : a ≠ 0 := hw_signedVal_ne_zero H h₁
  have hb0 : b ≠ 0 := hw_signedVal_ne_zero H h₂
  have haM : a.natAbs ≤ M := (hw_signedVal_natAbs_le H h₁).trans hHM
  have hbM : b.natAbs ≤ M := (hw_signedVal_natAbs_le H h₂).trans hHM
  have hgcd : a.gcd b = (h₁.2.val + 1).gcd (h₂.2.val + 1) := by
    simp [a, b, Int.gcd_eq_natAbs]
  split_ifs with hdvd
  · have hmax0 : (0 : ℝ) < max a.natAbs b.natAbs := by positivity
    have hmax : max a.natAbs b.natAbs =
        max (h₁.2.val + 1) (h₂.2.val + 1) := by simp [a, b]
    rw [← hgcd, ← hmax]
    rw [show (4 : ℝ) * (M + 1) * ((a.gcd b : ℝ) / max a.natAbs b.natAbs) =
        (4 * (M + 1) * (a.gcd b : ℝ)) / max a.natAbs b.natAbs by ring]
    rw [le_div_iff₀ hmax0]
    exact_mod_cast hw_pairFiber_card_mul_max_le M ha0 hb0 haM hbM
  · have hempty : hwPairFiber M a b n = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      apply hdvd
      rw [← hgcd]
      exact hw_gcd_dvd_natAbs_of_pairFiber_nonempty M ⟨p, hp⟩
    have hempty' : hwPairFiber M (hwSignedVal H h₁) (hwSignedVal H h₂) n = ∅ := by
      simpa [a, b] using hempty
    simp [hempty']

end MathlibExt.NumberTheory.HilbertWaringWanted
