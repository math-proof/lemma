module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ}
-- given
  (j : RothBox r) :
-- imply
  rothWeight r (fun h ↦ j h) = rothCenteredSum r j + (m : ℝ) / 2 := by
-- proof
  unfold rothWeight rothCenteredSum rothCentered
  rw [Finset.sum_sub_distrib]
  simp
  ring


-- created on 2026-10-21
-- updated on 2026-12-21
