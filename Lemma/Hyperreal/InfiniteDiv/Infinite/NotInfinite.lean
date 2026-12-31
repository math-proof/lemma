import Lemma.Hyperreal.NotInfinite.is.Any_LeAbs
import Lemma.Nat.Gt.of.Gt.Ge
import Lemma.Rat.AbsDiv.eq.DivAbsS
import Lemma.Rat.LtMul.is.Lt_Div.of.Gt_0
open Hyperreal Rat Nat


/--
attribute generated:
- [path](?lemma=Hyperreal.InfiniteDiv.Infinite.NotInfinite)
- [mt](?lemma=Hyperreal.NotInfinite.NotInfiniteDiv.NotInfinite)
- [mt 1](?lemma=Hyperreal.Infinite.Infinite.NotInfiniteDiv)
the hypotheses are arranged in the constructor order of division a / b
-/
@[path, mt, mt 1]
private lemma main
  [NeZero (b : ℝ*)]
  {a : ℝ*}
-- given
  (h_a : a → ∞)
  (h_b : ¬b → ∞) :
-- imply
  (a / b) → ∞ := by
-- proof
  have h_b_ne := NeZero.ne b
  apply Infinite.of.All_GtAbs
  intro ⟨δ, hδ⟩
  simp [AbsDiv.eq.DivAbsS]
  let ⟨⟨B, h_B⟩, h_B_le⟩ := Any_LeAbs.of.NotInfinite h_b
  apply Lt_Div.of.LtMul.Gt_0
  ·
    simpa
  ·
    apply Gt.of.Gt.Ge ((All_GtAbs.of.Infinite h_a) ⟨B * δ, by nlinarith⟩)
    simp_all


-- created on 2025-12-17
-- updated on 2026-12-31
