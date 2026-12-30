module
public import Mathlib
public import Notation.Algebra.Power
public import Def.v1.Atlas.BooleanFunctions.code.UniqueGames.Part8
public section
open Finset UniqueGames
open scoped Real


namespace UniqueGames

/--
[fractionSatisfied_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/UniqueGames.lean)
-/
theorem fractionSatisfied_le_one
  [DecidableEq V]
  [DecidableEq W]
  {k : ℕ}
  {g : UniqueGame V W k}
  {l : Labeling V W k} :
-- imply
  1 ≥ fractionSatisfied g l := by
-- proof
  unfold fractionSatisfied numSatisfiedEdges numEdges
  rw [ge_iff_le]
  if h : (g.edges.card : ℝ) = 0 then
    simp [h]
  else
    rw [div_le_one (by positivity : (0 : ℝ) < (g.edges.card : ℝ))]
    exact_mod_cast Finset.card_filter_le _ _

end UniqueGames

namespace UniqueGames

/--
[bddAbove_fractionSatisfied](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/UniqueGames.lean)
-/
theorem bddAbove_fractionSatisfied
  [DecidableEq V]
  [DecidableEq W]
  {k : ℕ}
  {g : UniqueGame V W k} :
-- imply
  BddAbove (Set.range (fun l : Labeling V W k => fractionSatisfied g l)) :=
-- proof
  ⟨1, fun _ ⟨lab, hlab⟩ => hlab ▸ fractionSatisfied_le_one (g := g) (l := lab)⟩

end UniqueGames

namespace UniqueGames

/--
[fractionSatisfied_le_value](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/UniqueGames.lean)
-/
theorem fractionSatisfied_le_value
  [DecidableEq V]
  [DecidableEq W]
  {k : ℕ}
  {g : UniqueGame V W k}
  {l : Labeling V W k} :
-- imply
  fractionSatisfied g l ≤ value g :=
-- proof
  le_ciSup (bddAbove_fractionSatisfied (g := g)) l

end UniqueGames

namespace UniqueGames

/--
[fractionSatisfied_le_of_value_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/UniqueGames.lean)
-/
theorem fractionSatisfied_le_of_value_le
  [DecidableEq V]
  [DecidableEq W]
  {k : ℕ}
  {g : UniqueGame V W k}
  {δ : ℝ}
  {l : Labeling V W k}
-- given
  (h : value g ≤ δ) :
-- imply
  fractionSatisfied g l ≤ δ :=
-- proof
  le_trans (fractionSatisfied_le_value (g := g) (l := l)) h

end UniqueGames

namespace MaxCut

/--
[longCode_MIS_stabBound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/UniqueGames.lean)
-/
theorem longCode_MIS_stabBound
  {ρ ε' : ℝ}
-- given
  (h : ρ > 0)
  (h' : ρ < 1)
  (h'' : ε' > 0) :
-- imply
  ∃ δ_MIS > 0, ∀ (k : ℕ) (δ : ℝ), δ > 0 → δ ≤ δ_MIS → δ < 1 → maxBalancedNoiseStab ρ δ k ≤ 1 - 2 / π * Real.arccos ρ + ε' := by
-- proof
  obtain ⟨δ_MIS, hδ_MIS_pos, hMIS⟩ := mis_combinatorial_bound ρ ε' h h' h''
  refine ⟨δ_MIS, hδ_MIS_pos, fun k δ hδ_pos hδ_le hδ_lt => ?_⟩
  unfold maxBalancedNoiseStab
  set S := {s : ℝ | ∃ f : (Fin k → Bool) → ℝ,
    (∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ i : Fin k,
      1 / (2 : ℝ) ^ k * ∑ x : Fin k → Bool, (f x - f (Function.update x i (!(x i))))² / 4 ≤ δ) ∧
    1 / (2 : ℝ) ^ k * ∑ x : Fin k → Bool, f x = 0 ∧
    s = 1 / (2 : ℝ) ^ k * ∑ x : Fin k → Bool,
      f x * (1 / (2 : ℝ) ^ k * ∑ y : Fin k → Bool,
        (∏ i : Fin k, if x i = y i then 1 else ρ) * f y)}
  if hne : S.Nonempty then
    apply csSup_le hne
    intro s hs
    obtain ⟨f, hbnd, hinf, hbal, hs_eq⟩ := hs
    rw [hs_eq]
    apply hMIS k f hbnd _ hbal
    intro i
    exact le_trans (hinf i) hδ_le
  else
    have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Real.sSup_empty]
    have harccos_lt : Real.arccos ρ < π / 2 := Real.arccos_lt_pi_div_two.mpr h
    have h_frac : 2 / π * Real.arccos ρ < 1 := by
      have h1 : 2 / π * Real.arccos ρ < 2 / π * (π / 2) :=
        mul_lt_mul_of_pos_left harccos_lt (by positivity)
      linarith [show 2 / π * (π / 2) = 1 by field_simp]
    linarith

end MaxCut


-- created on 2026-10-23
-- updated on 2026-12-29
