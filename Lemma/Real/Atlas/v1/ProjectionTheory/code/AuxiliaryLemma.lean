module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProjectionTheory.code.AuxiliaryLemma
open Finset IncidenceGeometry


/--
[AffineLine.card_toFinset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/AuxiliaryLemma.lean)
-/
public abbrev IncidenceGeometry.AffineLine.card_toFinset
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {L : AffineLine p} :
-- imply
  L.toFinset.card = p := by
-- proof
  unfold IncidenceGeometry.AffineLine.toFinset
  obtain ha | hb := L.nondegenerate
  ·
    have h1 : ∀ y : ZMod p, ∃! x : ZMod p, L.a * x + L.b * y = L.c := by
      intro y
      use L.a⁻¹ * (L.c - L.b * y)
      refine ⟨?_, ?_⟩
      ·
        dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        abel
      ·
        intro x' hx'
        have hax : L.a * x' = L.c - L.b * y := by linear_combination hx'
        calc
          _ = L.a⁻¹ * (L.a * x') := by
            rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
          _ = L.a⁻¹ * (L.c - L.b * y) := by rw [hax]
    have h2 : (univ.filter (fun pt : ZMod p × ZMod p => L.a * pt.1 + L.b * pt.2 = L.c)).card =
      (univ : Finset (ZMod p)).card := by
      apply Finset.card_bij (fun pt _ => pt.2)
      ·
        intro pt _
        exact mem_univ _
      ·
        intro ⟨x₁, y₁⟩ h1m ⟨x₂, y₂⟩ h2m heq
        simp only [mem_filter, mem_univ, true_and] at h1m h2m
        simp only at heq
        subst heq
        exact Prod.ext ((h1 y₁).unique h1m h2m) rfl
      ·
        intro y _
        obtain ⟨x, hx, _⟩ := h1 y
        exact ⟨⟨x, y⟩, by simp [hx], rfl⟩
    rw [h2]
    exact ZMod.card p
  ·
    have h1 : ∀ x : ZMod p, ∃! y : ZMod p, L.a * x + L.b * y = L.c := by
      intro x
      use L.b⁻¹ * (L.c - L.a * x)
      refine ⟨?_, ?_⟩
      ·
        dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
        abel
      ·
        intro y' hy'
        have hby : L.b * y' = L.c - L.a * x := by linear_combination hy'
        calc
          _ = L.b⁻¹ * (L.b * y') := by
            rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
          _ = L.b⁻¹ * (L.c - L.a * x) := by rw [hby]
    have h2 : (univ.filter (fun pt : ZMod p × ZMod p => L.a * pt.1 + L.b * pt.2 = L.c)).card =
      (univ : Finset (ZMod p)).card := by
      apply Finset.card_bij (fun pt _ => pt.1)
      ·
        intro pt _
        exact mem_univ _
      ·
        intro ⟨x₁, y₁⟩ h1m ⟨x₂, y₂⟩ h2m heq
        simp only [mem_filter, mem_univ, true_and] at h1m h2m
        simp only at heq
        subst heq
        exact Prod.ext rfl ((h1 x₁).unique h1m h2m)
      ·
        intro x _
        obtain ⟨y, hy, _⟩ := h1 x
        exact ⟨⟨x, y⟩, by simp [hy], rfl⟩
    rw [h2]
    exact ZMod.card p

set_option linter.unusedVariables false in
/--
[perp_transitivity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/AuxiliaryLemma.lean)
-/
public abbrev IncidenceGeometry.perp_transitivity
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  [Field F]
  {a₁ b₁ a₂ b₂ dx dy ux uy : F}
-- given
  (hnd1 : a₁ ≠ 0 ∨ b₁ ≠ 0)
  (hdir : dx ≠ 0 ∨ dy ≠ 0)
  (h0 : a₁ * dx + b₁ * dy = 0)
  (h1 : a₂ * dx + b₂ * dy = 0)
  (h2 : a₁ * ux + b₁ * uy = 0) :
-- imply
  a₂ * ux + b₂ * uy = 0 := by
-- proof
  if heq : uy * dx = ux * dy then
    have key : (a₂ * ux + b₂ * uy) * dx = 0 := by
      have hkey : (a₂ * ux + b₂ * uy) * dx = ux * (a₂ * dx + b₂ * dy) := by
        linear_combination b₂ * heq
      rw [hkey, h1, mul_zero]
    have key2 : (a₂ * ux + b₂ * uy) * dy = 0 := by
      have hkey : (a₂ * ux + b₂ * uy) * dy = uy * (a₂ * dx + b₂ * dy) := by
        linear_combination -a₂ * heq
      rw [hkey, h1, mul_zero]
    obtain hdx | hdy := hdir
    · exact mul_right_cancel₀ hdx (by rw [key, zero_mul])
    · exact mul_right_cancel₀ hdy (by rw [key2, zero_mul])
  else
    exfalso
    have ha : a₁ * (uy * dx - ux * dy) = 0 := by
      linear_combination uy * h0 - dy * h2
    have hb : b₁ * (uy * dx - ux * dy) = 0 := by
      linear_combination -ux * h0 + dx * h2
    have hdet : uy * dx - ux * dy ≠ 0 := sub_ne_zero.mpr heq
    obtain ha1 | hb1 := hnd1
    · exact ha1 ((mul_eq_zero.mp ha).elim id fun h => absurd h hdet)
    · exact hb1 ((mul_eq_zero.mp hb).elim id fun h => absurd h hdet)

/--
[AffineLine.inter_card_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/AuxiliaryLemma.lean)
-/
public abbrev IncidenceGeometry.AffineLine.inter_card_le_one
  {p : ℕ}
  [hp : Fact (Nat.Prime p)]
  {L₁ L₂ : AffineLine p}
-- given
  (h : ¬ L₁.SamePointSet L₂) :
-- imply
  (L₁.toFinset ∩ L₂.toFinset).card ≤ 1 := by
-- proof
  rw [Finset.card_le_one]
  intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2
  simp only [AffineLine.toFinset, mem_inter, mem_filter, mem_univ, true_and] at h1 h2
  by_contra hne
  exfalso
  apply h
  unfold IncidenceGeometry.AffineLine.SamePointSet IncidenceGeometry.AffineLine.toFinset
  ext ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and]
  have hne' : (x₁, y₁) ≠ (x₂, y₂) := hne
  have hdir : x₁ - x₂ ≠ 0 ∨ y₁ - y₂ ≠ 0 := by
    by_contra hall
    simp only [not_or, Classical.not_not] at hall
    exact hne' (Prod.ext (sub_eq_zero.mp hall.1) (sub_eq_zero.mp hall.2))
  have hd1 : L₁.a * (x₁ - x₂) + L₁.b * (y₁ - y₂) = 0 := by
    linear_combination h1.1 - h2.1
  have hd2 : L₂.a * (x₁ - x₂) + L₂.b * (y₁ - y₂) = 0 := by
    linear_combination h1.2 - h2.2
  constructor
  ·
    intro hL1
    have hu : L₁.a * (x - x₁) + L₁.b * (y - y₁) = 0 := by
      linear_combination hL1 - h1.1
    linear_combination IncidenceGeometry.perp_transitivity (p := p)
      L₁.nondegenerate hdir hd1 hd2 hu + h1.2
  ·
    intro hL2
    have hu : L₂.a * (x - x₁) + L₂.b * (y - y₁) = 0 := by
      linear_combination hL2 - h1.2
    linear_combination IncidenceGeometry.perp_transitivity (p := p)
      L₂.nondegenerate hdir hd2 hd1 hu + h1.1


/--
[AffineLine.card_toFinset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/AuxiliaryLemma.lean)
-/
@[path]
private lemma main
  {p : ℕ} [Fact (Nat.Prime p)]
  {L : AffineLine p} :
-- imply
  L.toFinset.card = p :=
-- proof
  IncidenceGeometry.AffineLine.card_toFinset

/--
[perp_transitivity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/AuxiliaryLemma.lean)
-/
@[path]
private lemma perp_transitivity_path
  [Field F]
  {p : ℕ} [Fact (Nat.Prime p)]
  {a₁ b₁ a₂ b₂ d_x d_y u_x u_y : F}
-- given
  (h_nd : a₁ ≠ 0 ∨ b₁ ≠ 0)
  (h_dir : d_x ≠ 0 ∨ d_y ≠ 0)
  (h₀ : a₁ * d_x + b₁ * d_y = 0)
  (h₁ : a₂ * d_x + b₂ * d_y = 0)
  (h₂ : a₁ * u_x + b₁ * u_y = 0) :
-- imply
  a₂ * u_x + b₂ * u_y = 0 :=
-- proof
  IncidenceGeometry.perp_transitivity (p := p) h_nd h_dir h₀ h₁ h₂

/--
[AffineLine.inter_card_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/AuxiliaryLemma.lean)
-/
@[path]
private lemma inter_card_le_one_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {L₁ L₂ : AffineLine p}
-- given
  (h : ¬ L₁.SamePointSet L₂) :
-- imply
  (L₁.toFinset ∩ L₂.toFinset).card ≤ 1 :=
-- proof
  IncidenceGeometry.AffineLine.inter_card_le_one h


-- created on 2026-10-23
-- updated on 2026-12-16
