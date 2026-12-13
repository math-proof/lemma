import Mathlib
import Initialize.Tactic.Attr.Basic
import Notation.Algebra.Power
open Finset Fintype


/--
[CliqueFree.two_mul_r_mul_card_edgeFinset_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter2/Turan.lean)
-/
@[path]
private lemma main
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {r : ℕ}
  {h : G.CliqueFree (r + 1)} :
-- imply
  2 * r * #G.edgeFinset ≤ (r - 1) * (Fintype.card V)² :=
-- proof
  (Nat.mul_le_mul_left (2 * r) h.card_edgeFinset_le).trans SimpleGraph.mul_turanNumber_le

lemma SimpleGraph.CliqueFree.two_mul_r_mul_card_edgeFinset_le
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {r : ℕ}
  {h : G.CliqueFree (r + 1)} :
-- imply
  2 * r * #G.edgeFinset ≤ (r - 1) * (Fintype.card V)² :=
-- proof
  main (h := h)

/--
[CliqueFree.card_edgeFinset_le_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter2/Turan.lean)
-/
@[path]
private lemma card_edgeFinset_le_real
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {r : ℕ}
  {h : G.CliqueFree (r + 1)}
-- given
  (hr : r > 0) :
-- imply
  (#G.edgeFinset : ℝ) ≤ (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ)² / 2 := by
-- proof
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hle := SimpleGraph.CliqueFree.two_mul_r_mul_card_edgeFinset_le (h := h)
  have h1 : 1 ≤ r := hr
  have hR : 2 * (r : ℝ) * ↑(#G.edgeFinset) ≤ ((r : ℝ) - 1) * (↑(Fintype.card V))² := by
    exact_mod_cast hle
  have h2r : (0 : ℝ) < 2 * ↑r := mul_pos two_pos hr'
  have hne : (2 * (r : ℝ)) ≠ 0 := ne_of_gt h2r
  have hne' : (↑r : ℝ) ≠ 0 := ne_of_gt hr'
  calc
    _ = 2 * (r : ℝ) * (#G.edgeFinset : ℝ) / (2 * (r : ℝ)) :=
      (mul_div_cancel_left₀ (#G.edgeFinset : ℝ) hne).symm
    _ ≤ ((r : ℝ) - 1) * (Fintype.card V : ℝ)² / (2 * (r : ℝ)) :=
      div_le_div_of_nonneg_right hR (le_of_lt h2r)
    _ = (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ)² / 2 := by
      have key : (↑r - 1 : ℝ) / (↑r : ℝ) = 1 - 1 / (↑r : ℝ) := by
        rw [sub_div, div_self hne']
      rw [← key, div_mul_eq_mul_div]
      rw [show (2 : ℝ) * (↑r : ℝ) = (↑r : ℝ) * 2 from mul_comm _ _, ← div_div]

lemma SimpleGraph.CliqueFree.card_edgeFinset_le_real
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {r : ℕ}
  {h : G.CliqueFree (r + 1)}
-- given
  (hr : r > 0) :
-- imply
  (#G.edgeFinset : ℝ) ≤ (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ)² / 2 :=
-- proof
  _root_.card_edgeFinset_le_real (h := h) hr


-- created on 2026-10-23
-- updated on 2026-12-13
