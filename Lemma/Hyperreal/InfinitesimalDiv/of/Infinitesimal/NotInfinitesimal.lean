module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Hyperreal.NotInfinitesimal.is.Any_GeAbs
public import Lemma.Nat.Gt.of.Ge.Gt
public import Lemma.Nat.LeMulS.of.Le.Gt_0
public import Lemma.Rat.AbsDiv.eq.DivAbsS
public import Lemma.Rat.LtDiv.is.Lt_Mul.of.Gt_0
open Hyperreal Nat Rat
public section


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : a → 0)
  (h_b : ¬b → 0) :
-- imply
  (a / b) → 0 := by
-- proof
  apply Infinitesimal.of.All_LtAbs
  intro ⟨δ, hδ⟩
  simp [AbsDiv.eq.DivAbsS]
  let ⟨⟨B, h_B⟩, h_B_le⟩ := Any_GeAbs.of.NotInfinitesimal h_b
  apply LtDiv.of.Lt_Mul.Gt_0
  ·
    apply Gt.of.Ge.Gt h_B_le
    simpa
  ·
    have h_a := All_LtAbs.of.Infinitesimal h_a
    calc _ < _ := h_a ⟨B * δ, by nlinarith⟩
      _ ≤ _ := LeMulS.of.Le.Gt_0 h_B_le (by simpa)


-- created on 2025-12-09
-- updated on 2026-11-29
