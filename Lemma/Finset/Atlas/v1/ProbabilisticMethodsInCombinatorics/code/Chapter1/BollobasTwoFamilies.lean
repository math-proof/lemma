module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Chapter1.BollobasTwoFamilies
open Finset Nat BigOperators BollobasTwoFamilies
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[disjoint_goodPerms](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/BollobasTwoFamilies.lean)
-/
@[path]
private lemma main
  [DecidableEq α]
  [Fintype α]
  {S₁ T₁ S₂ T₂ : Finset α}
-- given
  (h₁ : (S₁ ∩ T₂).Nonempty)
  (h₂ : (S₂ ∩ T₁).Nonempty) :
-- imply
  Disjoint (goodPerms S₁ T₁) (goodPerms S₂ T₂) := by
-- proof
  simp only [goodPerms]
  apply Finset.disjoint_filter.mpr
  intro σ _ hσ₁ hσ₂
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  rw [Finset.mem_inter] at hx hy
  have hxy := hσ₁ x hx.1 y hy.2
  have hyx := hσ₂ y hy.1 x hx.2
  exact absurd (lt_trans hxy hyx) (lt_irrefl _)


/--
[disjoint_goodPerms](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/BollobasTwoFamilies.lean)
-/
public abbrev BollobasTwoFamilies.disjoint_goodPerms := @_root_.main


/--
[choose_pos_of_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/BollobasTwoFamilies.lean)
-/
@[path]
private lemma choose_pos_of_add_path
  [DecidableEq α]
  [Fintype α]
  {a b : ℕ} :
-- imply
  0 < (a + b).choose a :=
-- proof
  Nat.choose_pos (Nat.le_add_right a b)


-- created on 2026-10-23
-- updated on 2026-12-30