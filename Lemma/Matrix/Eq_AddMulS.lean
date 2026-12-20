import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow
import Def.EllipticCurve_RubinSilverbergFamily
open RubinSilverberg


private lemma mul_apply_two
  [Field K]
-- given
  (g h : K ^ [2, 2]) (i j : Fin 2) :
-- imply
  (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
-- proof
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma kleinVHom_smul
  [Field K]
-- given
  (c n d : K) :
-- imply
  kleinVHom (c * n) (c * d) = c ^ 12 * kleinVHom n d := by
-- proof
  unfold kleinVHom; ring

private lemma kleinVHom_one
  [Field K]
-- given
  (u : K) :
-- imply
  kleinVHom u 1 = kleinV u := by
-- proof
  unfold kleinVHom kleinV; ring

private lemma kleinVHom_zero
  [Field K]
-- given
  (n : K) :
-- imply
  kleinVHom n 0 = 0 := by
-- proof
  unfold kleinVHom; ring

private lemma moebDen_ne_zero
  [Field K]
  {g : K ^ [2, 2]} {u : K}
-- given
  (h₀ : IsIcoSymmetry g)
  (h₁ : kleinV u ≠ 0) :
-- imply
  moebDen g u ≠ 0 := by
-- proof
  intro h
  have key := h₀.2.1 u 1
  rw [mul_one, mul_one, show g 1 0 * u + g 1 1 = moebDen g u from rfl, h, kleinVHom_zero,
    kleinVHom_one] at key
  exact h₁ key.symm

private lemma moebDen_mul_moeb
  [Field K]
  {g : K ^ [2, 2]} {u : K}
-- given
  (h : moebDen g u ≠ 0) :
-- imply
  moebDen g u * moeb g u = g 0 0 * u + g 0 1 := by
-- proof
  unfold moeb
  rw [show g 1 0 * u + g 1 1 = moebDen g u from rfl]
  field_simp [h]

private lemma kleinV_moeb
  [Field K]
  {g : K ^ [2, 2]} {u : K}
-- given
  (h₀ : IsIcoSymmetry g)
  (h₁ : kleinV u ≠ 0) :
-- imply
  moebDen g u ^ 12 * kleinV (moeb g u) = kleinV u := by
-- proof
  have hd := moebDen_ne_zero h₀ h₁
  have key := h₀.2.1 u 1
  rw [mul_one, mul_one, show g 1 0 * u + g 1 1 = moebDen g u from rfl, kleinVHom_one,
    ← moebDen_mul_moeb hd] at key
  rw [← kleinVHom_one, ← key, ← kleinVHom_smul, mul_one]

private lemma kleinV_moeb_ne_zero
  [Field K]
  {g : K ^ [2, 2]} {u : K}
-- given
  (h₀ : IsIcoSymmetry g)
  (h₁ : kleinV u ≠ 0) :
-- imply
  kleinV (moeb g u) ≠ 0 := by
-- proof
  intro h
  have := kleinV_moeb h₀ h₁
  rw [h, mul_zero] at this
  exact h₁ this.symm

private lemma moebDen_mul
  [Field K]
  {g h : K ^ [2, 2]} {u : K}
-- given
  (h₀ : moebDen h u ≠ 0) :
-- imply
  moebDen (g * h) u = moebDen h u * moebDen g (moeb h u) := by
-- proof
  have e := moebDen_mul_moeb h₀
  unfold moebDen at e ⊢
  rw [mul_apply_two, mul_apply_two]
  linear_combination -g 1 0 * e

private lemma moeb_mul
  [Field K]
  {g h : K ^ [2, 2]} {u : K}
-- given
  (h₀ : moebDen h u ≠ 0) :
-- imply
  moeb (g * h) u = moeb g (moeb h u) := by
-- proof
  have e := moebDen_mul_moeb h₀
  have f : moebDen h u = h 1 0 * u + h 1 1 := rfl
  have num : (g * h) 0 0 * u + (g * h) 0 1 = moebDen h u * (g 0 0 * moeb h u + g 0 1) := by
    rw [mul_apply_two, mul_apply_two]
    linear_combination -g 0 0 * e - g 0 1 * f
  have den : (g * h) 1 0 * u + (g * h) 1 1 = moebDen h u * (g 1 0 * moeb h u + g 1 1) := by
    rw [mul_apply_two, mul_apply_two]
    linear_combination -g 1 0 * e - g 1 1 * f
  conv_lhs => unfold moeb
  rw [num, den, mul_div_mul_left _ _ h₀]
  rfl

private lemma isIcoSymmetry_mul
  [Field K]
  {g h : K ^ [2, 2]}
-- given
  (h₀ : IsIcoSymmetry g)
  (h₁ : IsIcoSymmetry h) :
-- imply
  IsIcoSymmetry (g * h) := by
-- proof
  obtain ⟨gdet, gV, gH, gT, gD⟩ := h₀
  obtain ⟨hdet, hV', hH, hT, hD⟩ := h₁
  have lin : ∀ n d : K, (g * h) 0 0 * n + (g * h) 0 1 * d = g 0 0 * (h 0 0 * n + h 0 1 * d) + g 0 1 * (h 1 0 * n + h 1 1 * d) ∧ (g * h) 1 0 * n + (g * h) 1 1 * d = g 1 0 * (h 0 0 * n + h 0 1 * d) + g 1 1 * (h 1 0 * n + h 1 1 * d) := by
    intro n d
    simp only [mul_apply_two]
    constructor <;> ring
  refine ⟨by rw [Matrix.det_mul, gdet, hdet, mul_one], ?_, ?_, ?_, ?_⟩
  ·
    intro n d; rw [(lin n d).1, (lin n d).2, gV, hV']
  ·
    intro n d; rw [(lin n d).1, (lin n d).2, gH, hH]
  ·
    intro n d; rw [(lin n d).1, (lin n d).2, gT, hT]
  ·
    intro u hVu _
    have hg' : IsIcoSymmetry g := ⟨gdet, gV, gH, gT, gD⟩
    have hh'' : IsIcoSymmetry h := ⟨hdet, hV', hH, hT, hD⟩
    have hdh : moebDen h u ≠ 0 := moebDen_ne_zero hh'' hVu
    have hVv : kleinV (moeb h u) ≠ 0 := kleinV_moeb_ne_zero hh'' hVu
    have hdg : moebDen g (moeb h u) ≠ 0 := moebDen_ne_zero hg' hVv
    obtain ⟨gb, gc⟩ := gD (moeb h u) hVv hdg
    obtain ⟨hb, hc⟩ := hD u hVu hdh
    rw [moebDen_mul hdh, moeb_mul hdh]
    constructor
    ·
      calc
        _ = moebDen h u * (g 0 0 * rsBeta (moeb h u) + g 0 1 * rsGamma (moeb h u)) := by
          rw [mul_assoc, gb]
        _ = g 0 0 * (moebDen h u * rsBeta (moeb h u)) + g 0 1 * (moebDen h u * rsGamma (moeb h u)) := by
          ring
        _ = (g * h) 0 0 * rsBeta u + (g * h) 0 1 * rsGamma u := by
          rw [hb, hc, mul_apply_two, mul_apply_two]; ring
    ·
      calc
        _ = moebDen h u * (g 1 0 * rsBeta (moeb h u) + g 1 1 * rsGamma (moeb h u)) := by
          rw [mul_assoc, gc]
        _ = g 1 0 * (moebDen h u * rsBeta (moeb h u)) + g 1 1 * (moebDen h u * rsGamma (moeb h u)) := by
          ring
        _ = (g * h) 1 0 * rsBeta u + (g * h) 1 1 * rsGamma u := by
          rw [hb, hc, mul_apply_two, mul_apply_two]; ring

open RubinSilverberg in
/--
[RubinSilverberg_IsIcoSymmetry_mul](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_RubinSilverberg_IsIcoSymmetry_mul.lean)
-/
@[path]
private lemma main
  [Field K] [CharZero K]
  {g h : K ^ [2, 2]}
-- given
  (h₀ : IsIcoSymmetry g)
  (h₁ : IsIcoSymmetry h) :
-- imply
  IsIcoSymmetry (g * h) :=
-- proof
  isIcoSymmetry_mul h₀ h₁


-- created on 2026-10-23
-- updated on 2026-12-20
