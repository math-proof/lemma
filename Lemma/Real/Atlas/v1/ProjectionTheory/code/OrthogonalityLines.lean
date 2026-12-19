module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Def.v1.Atlas.ProjectionTheory.code.OrthogonalityLines
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Finset OrthogonalityLines


/--
[affineLine_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
@[path]
private lemma main
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b c : ZMod p}
-- given
  (h : (a, b) ≠ (0, 0)) :
-- imply
  (affineLine a b c).card = p := by
-- proof
  unfold affineLine
  if hb : b = 0 then
    have ha : a ≠ 0 := by intro ha; exact h (Prod.ext ha hb)
    subst hb; simp only [zero_mul, add_zero]
    have h_eq : Finset.univ.filter (fun xy : ZMod p × ZMod p => a * xy.1 = c) =
      (Finset.univ : Finset (ZMod p)).image (fun y => (a⁻¹ * c, y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      ·
        intro hx
        exact ⟨y, mul_left_cancel₀ ha (by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, hx.symm]), rfl⟩
      ·
        rintro ⟨y', hx, hy⟩
        rw [← hx, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    rw [h_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      Finset.card_univ, ZMod.card]
  else
    have h_eq : Finset.univ.filter (fun xy : ZMod p × ZMod p => a * xy.1 + b * xy.2 = c) =
      (Finset.univ : Finset (ZMod p)).image (fun x => (x, b⁻¹ * (c - a * x))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      ·
        intro hx
        refine ⟨x, rfl, ?_⟩
        have key : b * y = c - a * x := by linear_combination hx
        calc
          _ = b⁻¹ * (b * y) := by rw [key]
          _ = y := inv_mul_cancel_left₀ hb y
      ·
        rintro ⟨x', hx, hy⟩
        rw [← hx, ← hy]
        have : b * (b⁻¹ * (c - a * x')) = c - a * x' := mul_inv_cancel_left₀ hb _
        linear_combination this
    rw [h_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_univ, ZMod.card]

/--
[IsAffineLine.card_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
@[path]
private lemma card_eq_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {L : Finset (ZMod p × ZMod p)}
-- given
  (h_L : IsAffineLine L) :
-- imply
  L.card = p := by
-- proof
  obtain ⟨a, b, c, hab, rfl⟩ := h_L
  exact main hab

/--
[linear_system_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
@[path]
private lemma linear_system_unique_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a₁ b₁ a₂ b₂ d_x d_y : ZMod p}
-- given
  (h_det : a₁ * b₂ - a₂ * b₁ ≠ 0)
  (h_eq1 : a₁ * d_x + b₁ * d_y = 0)
  (h_eq2 : a₂ * d_x + b₂ * d_y = 0) :
-- imply
  d_x = 0 ∧ d_y = 0 := by
-- proof
  refine ⟨?_, ?_⟩
  · exact (mul_eq_zero.mp (by linear_combination b₂ * h_eq1 - b₁ * h_eq2)).resolve_left h_det
  · exact (mul_eq_zero.mp (by linear_combination -(a₂ * h_eq1 - a₁ * h_eq2))).resolve_left h_det

/--
[affineLine_mem_iff_of_proportional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
@[path]
private lemma affineLine_mem_iff_of_proportional_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a₁ b₁ c₁ a₂ b₂ c₂ x' y' : ZMod p}
-- given
  (h_ab₁ : (a₁, b₁) ≠ (0, 0))
  (h_ab₂ : (a₂, b₂) ≠ (0, 0))
  (h_sub : a₁ * b₂ = a₂ * b₁)
  (h_cross_b : c₁ * b₂ = c₂ * b₁)
  (h_cross_a : c₁ * a₂ = c₂ * a₁) :
-- imply
  a₁ * x' + b₁ * y' = c₁ ↔ a₂ * x' + b₂ * y' = c₂ := by
-- proof
  constructor
  ·
    intro h'
    if ha₁ : a₁ = 0 then
      have hb₁ : b₁ ≠ 0 := by intro hb₁; exact h_ab₁ (Prod.ext ha₁ hb₁)
      have ha₂ : a₂ = 0 := by
        have : a₂ * b₁ = 0 := by rw [← h_sub, ha₁, zero_mul]
        exact (mul_eq_zero.mp this).resolve_right hb₁
      simp only [ha₁, ha₂, zero_mul, zero_add] at h' ⊢
      apply mul_left_cancel₀ hb₁
      calc
        _ = b₂ * (b₁ * y') := by ring
        _ = b₂ * c₁ := by rw [h']
        _ = c₁ * b₂ := by ring
        _ = c₂ * b₁ := h_cross_b
        _ = b₁ * c₂ := by ring
    else
      apply mul_left_cancel₀ ha₁
      calc
        _ = a₂ * (a₁ * x' + b₁ * y') + (a₁ * b₂ - a₂ * b₁) * y' := by ring
        _ = a₂ * c₁ + (a₁ * b₂ - a₂ * b₁) * y' := by rw [h']
        _ = a₂ * c₁ + 0 := by rw [sub_eq_zero.mpr h_sub, zero_mul]
        _ = c₁ * a₂ := by ring
        _ = c₂ * a₁ := h_cross_a
        _ = a₁ * c₂ := by ring
  ·
    intro h'
    if ha₂ : a₂ = 0 then
      have hb₂ : b₂ ≠ 0 := by intro hb₂; exact h_ab₂ (Prod.ext ha₂ hb₂)
      have ha₁' : a₁ = 0 := by
        have : a₁ * b₂ = 0 := by rw [h_sub, ha₂, zero_mul]
        exact (mul_eq_zero.mp this).resolve_right hb₂
      simp only [ha₂, ha₁', zero_mul, zero_add] at h' ⊢
      apply mul_left_cancel₀ hb₂
      calc
        _ = b₁ * (b₂ * y') := by ring
        _ = b₁ * c₂ := by rw [h']
        _ = c₂ * b₁ := by ring
        _ = c₁ * b₂ := h_cross_b.symm
        _ = b₂ * c₁ := by ring
    else
      apply mul_left_cancel₀ ha₂
      calc
        _ = a₁ * (a₂ * x' + b₂ * y') + (a₂ * b₁ - a₁ * b₂) * y' := by ring
        _ = a₁ * c₂ + (a₂ * b₁ - a₁ * b₂) * y' := by rw [h']
        _ = a₁ * c₂ + 0 := by rw [sub_eq_zero.mpr h_sub.symm, zero_mul]
        _ = c₂ * a₁ := by ring
        _ = c₁ * a₂ := h_cross_a.symm
        _ = a₂ * c₁ := by ring

/--
[affineLine_inter_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
@[path]
private lemma affineLine_inter_card_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a₁ b₁ c₁ a₂ b₂ c₂ : ZMod p}
-- given
  (h_ab₁ : (a₁, b₁) ≠ (0, 0))
  (h_ab₂ : (a₂, b₂) ≠ (0, 0))
  (h_dist : affineLine a₁ b₁ c₁ ≠ affineLine a₂ b₂ c₂) :
-- imply
  1 ≥ (affineLine a₁ b₁ c₁ ∩ affineLine a₂ b₂ c₂).card := by
-- proof
  unfold affineLine at h_dist ⊢
  have hinter_eq : Finset.univ.filter (fun xy : ZMod p × ZMod p => a₁ * xy.1 + b₁ * xy.2 = c₁) ∩
    Finset.univ.filter (fun xy => a₂ * xy.1 + b₂ * xy.2 = c₂) =
    Finset.univ.filter (fun xy => a₁ * xy.1 + b₁ * xy.2 = c₁ ∧ a₂ * xy.1 + b₂ * xy.2 = c₂) := by
    ext x; simp [Finset.mem_filter, Finset.mem_inter]
  change (Finset.univ.filter (fun xy : ZMod p × ZMod p => a₁ * xy.1 + b₁ * xy.2 = c₁) ∩
    Finset.univ.filter (fun xy => a₂ * xy.1 + b₂ * xy.2 = c₂)).card ≤ 1
  rw [hinter_eq, Finset.card_le_one]
  intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  obtain ⟨h1a, h1b⟩ := h₁
  obtain ⟨h2a, h2b⟩ := h₂
  have heq1 : a₁ * (x₁ - x₂) + b₁ * (y₁ - y₂) = 0 := by linear_combination h1a - h2a
  have heq2 : a₂ * (x₁ - x₂) + b₂ * (y₁ - y₂) = 0 := by linear_combination h1b - h2b
  if hdet : a₁ * b₂ - a₂ * b₁ ≠ 0 then
    obtain ⟨hdx, hdy⟩ := linear_system_unique_path hdet heq1 heq2
    exact Prod.ext (sub_eq_zero.mp hdx) (sub_eq_zero.mp hdy)
  else
    simp only [not_not] at hdet
    exfalso; apply h_dist
    have hsub : a₁ * b₂ = a₂ * b₁ := sub_eq_zero.mp hdet
    have hcross_b : c₁ * b₂ = c₂ * b₁ := by
      rw [← h1a, ← h1b]
      linear_combination x₁ * hsub
    have hcross_a : c₁ * a₂ = c₂ * a₁ := by
      rw [← h1a, ← h1b]
      linear_combination -y₁ * hsub
    ext ⟨x', y'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact affineLine_mem_iff_of_proportional_path h_ab₁ h_ab₂ hsub hcross_b hcross_a

/--
[IsAffineLine.inter_card_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
@[path]
private lemma inter_card_le_one_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {L₁ L₂ : Finset (ZMod p × ZMod p)}
-- given
  (h_L₁ : IsAffineLine L₁)
  (h_L₂ : IsAffineLine L₂)
  (h_dist : L₁ ≠ L₂) :
-- imply
  1 ≥ (L₁ ∩ L₂).card := by
-- proof
  obtain ⟨a₁, b₁, c₁, hab₁, rfl⟩ := h_L₁
  obtain ⟨a₂, b₂, c₂, hab₂, rfl⟩ := h_L₂
  exact affineLine_inter_card_path hab₁ hab₂ h_dist

/--
[innerProduct_highFreq_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
@[path]
private lemma innerProduct_highFreq_eq_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {L₁ L₂ : Finset (ZMod p × ZMod p)}
-- given
  (h_L₁ : L₁.card = p)
  (h_L₂ : L₂.card = p) :
-- imply
  ∑ x : ZMod p × ZMod p, lineHighFreq L₁ x * lineHighFreq L₂ x = ((L₁ ∩ L₂).card : ℝ) - 1 := by
-- proof
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  unfold lineHighFreq
  have hexpand : ∀ x : ZMod p × ZMod p,
    ((if x ∈ L₁ then (1 : ℝ) else 0) - (p : ℝ)⁻¹) *
    ((if x ∈ L₂ then (1 : ℝ) else 0) - (p : ℝ)⁻¹) =
    (if x ∈ L₁ then (1 : ℝ) else 0) * (if x ∈ L₂ then (1 : ℝ) else 0) -
    (p : ℝ)⁻¹ * (if x ∈ L₁ then (1 : ℝ) else 0) -
    (p : ℝ)⁻¹ * (if x ∈ L₂ then (1 : ℝ) else 0) + (p : ℝ)⁻¹² := by
    intro x; ring
  simp_rw [hexpand]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  have hS1 : ∑ x : ZMod p × ZMod p,
    (if x ∈ L₁ then (1 : ℝ) else 0) * (if x ∈ L₂ then (1 : ℝ) else 0) =
    ((L₁ ∩ L₂).card : ℝ) := by
    have h1 : ∀ x, (if x ∈ L₁ then (1 : ℝ) else 0) * (if x ∈ L₂ then (1 : ℝ) else 0) =
      if (x ∈ L₁ ∧ x ∈ L₂) then 1 else 0 := by intro x; split_ifs <;> simp_all
    have h2 : (fun x => if x ∈ L₁ ∧ x ∈ L₂ then (1 : ℝ) else 0) =
      fun x => if x ∈ L₁ ∩ L₂ then 1 else 0 := by ext x; simp [mem_inter]
    simp_rw [h1, h2]
    rw [sum_boole]
    have h3 : (univ.filter (· ∈ L₁ ∩ L₂)).card = (L₁ ∩ L₂).card := by
      congr 1; ext x; simp
    exact_mod_cast h3
  have hS2 : ∑ x : ZMod p × ZMod p,
    (p : ℝ)⁻¹ * (if x ∈ L₁ then (1 : ℝ) else 0) = 1 := by
    rw [← mul_sum, sum_boole]
    have h2 : ((univ.filter (· ∈ L₁)).card : ℝ) = (p : ℝ) := by
      have h3 : (univ.filter (· ∈ L₁)).card = L₁.card := by congr 1; ext x; simp
      exact_mod_cast (h3 ▸ h_L₁)
    rw [h2]
    exact inv_mul_cancel₀ hp
  have hS3 : ∑ x : ZMod p × ZMod p,
    (p : ℝ)⁻¹ * (if x ∈ L₂ then (1 : ℝ) else 0) = 1 := by
    rw [← mul_sum, sum_boole]
    have h2 : ((univ.filter (· ∈ L₂)).card : ℝ) = (p : ℝ) := by
      have h3 : (univ.filter (· ∈ L₂)).card = L₂.card := by congr 1; ext x; simp
      exact_mod_cast (h3 ▸ h_L₂)
    rw [h2]
    exact inv_mul_cancel₀ hp
  have hS4 : ∑ x : ZMod p × ZMod p, (p : ℝ)⁻¹² = 1 := by
    rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, inv_pow]
    push_cast
    field_simp
  rw [hS1, hS2, hS3, hS4]
  ring

/--
[orthogonality_lines](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
@[path]
private lemma orthogonality_lines_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {L₁ L₂ : Finset (ZMod p × ZMod p)}
-- given
  (h_L₁ : IsAffineLine L₁)
  (h_L₂ : IsAffineLine L₂)
  (h_dist : L₁ ≠ L₂) :
-- imply
  0 ≥ ∑ x : ZMod p × ZMod p, lineHighFreq L₁ x * lineHighFreq L₂ x := by
-- proof
  rw [innerProduct_highFreq_eq_path (L₁ := L₁) (L₂ := L₂) (card_eq_path h_L₁) (card_eq_path h_L₂)]
  have hinter := inter_card_le_one_path h_L₁ h_L₂ h_dist
  have hcard : ((L₁ ∩ L₂).card : ℝ) ≤ 1 := by exact_mod_cast hinter
  linarith


/--
[affineLine_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
public abbrev OrthogonalityLines.affineLine_card
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {a b c : ZMod p}
-- given
  (hab : (a, b) ≠ (0, 0)) :
-- imply
  (affineLine a b c).card = p :=
-- proof
  main hab

/--
[IsAffineLine.card_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
public abbrev OrthogonalityLines.IsAffineLine.card_eq
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {L : Finset (ZMod p × ZMod p)}
-- given
  (hL : IsAffineLine L) :
-- imply
  L.card = p :=
-- proof
  card_eq_path hL

/--
[linear_system_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
public abbrev OrthogonalityLines.linear_system_unique
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {a₁ b₁ a₂ b₂ dx dy : ZMod p}
-- given
  (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
  (heq1 : a₁ * dx + b₁ * dy = 0)
  (heq2 : a₂ * dx + b₂ * dy = 0) :
-- imply
  dx = 0 ∧ dy = 0 :=
-- proof
  linear_system_unique_path hdet heq1 heq2

/--
[affineLine_mem_iff_of_proportional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
public abbrev OrthogonalityLines.affineLine_mem_iff_of_proportional
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {a₁ b₁ c₁ a₂ b₂ c₂ : ZMod p}
  {x' y' : ZMod p}
-- given
  (hab₁ : (a₁, b₁) ≠ (0, 0))
  (hab₂ : (a₂, b₂) ≠ (0, 0))
  (hsub : a₁ * b₂ = a₂ * b₁)
  (hcross_b : c₁ * b₂ = c₂ * b₁)
  (hcross_a : c₁ * a₂ = c₂ * a₁) :
-- imply
  a₁ * x' + b₁ * y' = c₁ ↔ a₂ * x' + b₂ * y' = c₂ :=
-- proof
  affineLine_mem_iff_of_proportional_path hab₁ hab₂ hsub hcross_b hcross_a

/--
[affineLine_inter_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
public abbrev OrthogonalityLines.affineLine_inter_card
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {a₁ b₁ c₁ a₂ b₂ c₂ : ZMod p}
-- given
  (hab₁ : (a₁, b₁) ≠ (0, 0))
  (hab₂ : (a₂, b₂) ≠ (0, 0))
  (hdist : affineLine a₁ b₁ c₁ ≠ affineLine a₂ b₂ c₂) :
-- imply
  (affineLine a₁ b₁ c₁ ∩ affineLine a₂ b₂ c₂).card ≤ 1 :=
-- proof
  affineLine_inter_card_path hab₁ hab₂ hdist

/--
[IsAffineLine.inter_card_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
public abbrev OrthogonalityLines.IsAffineLine.inter_card_le_one
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {L₁ L₂ : Finset (ZMod p × ZMod p)}
-- given
  (hL₁ : IsAffineLine L₁)
  (hL₂ : IsAffineLine L₂)
  (hdist : L₁ ≠ L₂) :
-- imply
  (L₁ ∩ L₂).card ≤ 1 :=
-- proof
  inter_card_le_one_path hL₁ hL₂ hdist

/--
[innerProduct_highFreq_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
public abbrev OrthogonalityLines.innerProduct_highFreq_eq
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {L₁ L₂ : Finset (ZMod p × ZMod p)}
-- given
  (hL₁ : L₁.card = p)
  (hL₂ : L₂.card = p) :
-- imply
  ∑ x : ZMod p × ZMod p, lineHighFreq L₁ x * lineHighFreq L₂ x = ((L₁ ∩ L₂).card : ℝ) - 1 :=
-- proof
  innerProduct_highFreq_eq_path hL₁ hL₂

/--
[orthogonality_lines](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityLines.lean)
-/
public abbrev OrthogonalityLines.orthogonality_lines
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {L₁ L₂ : Finset (ZMod p × ZMod p)}
-- given
  (hL₁ : IsAffineLine L₁)
  (hL₂ : IsAffineLine L₂)
  (hdist : L₁ ≠ L₂) :
-- imply
  ∑ x : ZMod p × ZMod p, lineHighFreq L₁ x * lineHighFreq L₂ x ≤ 0 :=
-- proof
  orthogonality_lines_path hL₁ hL₂ hdist


-- created on 2026-10-23
-- updated on 2026-12-19
