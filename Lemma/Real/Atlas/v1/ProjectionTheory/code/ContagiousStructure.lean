module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Pointwise
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[contagious_structure_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/ContagiousStructure.lean)
-/
@[path]
private lemma main
  [CommRing Z]
  [IsDomain Z]
  [DecidableEq Z]
  {A : Finset Z}
  {t₁ t₂ : Z}
  {K : ℝ}
-- given
  (hK : 0 ≤ K)
  (ht₁ : t₁ ≠ 0)
  (h₁ : ((A - t₁ • A).card : ℝ) ≤ K * ↑(A.card))
  (h₂ : ((A - t₂ • A).card : ℝ) ≤ K * ↑(A.card)) :
-- imply
  ((A - (t₁ * t₂) • A).card : ℝ) ≤ K ^ 2 * ↑(A.card) := by
-- proof
  have ht₁_inj : Function.Injective (HSMul.hSMul t₁ : Z → Z) :=
    mul_right_injective₀ ht₁
  obtain hA | hA := A.eq_empty_or_nonempty
  · simp [hA]
  have hApos : (0 : ℝ) < ↑(A.card) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have card_smul : ∀ S : Finset Z, (t₁ • S).card = S.card := fun S => by
    simp only [Finset.smul_finset_def]
    exact Finset.card_image_of_injective S ht₁_inj
  have hmul_smul : (t₁ * t₂) • A = t₁ • (t₂ • A) := by
    ext x; simp [Finset.mem_smul_finset, mul_assoc]
  have hdiff : (t₁ * t₂) • A - t₁ • A = t₁ • (t₂ • A - A) := by
    rw [hmul_smul]; ext x
    simp only [Finset.mem_sub, Finset.mem_smul_finset]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by rw [smul_sub]⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨t₁ • a, ⟨a, ha, rfl⟩, t₁ • b, ⟨b, hb, rfl⟩, by rw [smul_sub]⟩
  have hcard_sym : (t₂ • A - A).card = (A - t₂ • A).card := by
    rw [← Finset.card_neg (t₂ • A - A)]; congr 1; ext x; simp [Finset.mem_sub]
  have hbound : ((((t₁ * t₂) • A - t₁ • A).card : ℝ) ≤ K * ↑(A.card)) := by
    rw [hdiff, card_smul, hcard_sym]; exact h₂
  have ruzsa := Finset.ruzsa_triangle_inequality_sub_sub_sub A (t₁ • A) ((t₁ * t₂) • A)
  have ruzsa_real : ((A - (t₁ * t₂) • A).card : ℝ) * ↑(A.card) ≤
    ↑((A - t₁ • A).card) * ↑(((t₁ * t₂) • A - t₁ • A).card) := by
    have h := ruzsa
    rw [card_smul] at h
    exact_mod_cast h
  suffices h : ((A - (t₁ * t₂) • A).card : ℝ) * ↑(A.card) ≤ K ^ 2 * ↑(A.card) * ↑(A.card) from
    le_of_mul_le_mul_right (by linarith) hApos
  calc ((A - (t₁ * t₂) • A).card : ℝ) * ↑(A.card)
    _ ≤ ↑((A - t₁ • A).card) * ↑(((t₁ * t₂) • A - t₁ • A).card) := ruzsa_real
    _ ≤ (K * ↑(A.card)) * (K * ↑(A.card)) := by
      apply mul_le_mul h₁ hbound (by exact_mod_cast Nat.zero_le _) (by positivity)
    _ = K ^ 2 * ↑(A.card) * ↑(A.card) := by ring


-- created on 2026-10-23
-- updated on 2026-12-30