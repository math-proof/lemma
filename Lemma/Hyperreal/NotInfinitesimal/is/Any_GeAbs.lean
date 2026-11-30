module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Bool.NotAll.is.Any_Not
public import Lemma.Hyperreal.Infinitesimal.is.All_LtAbs
open Hyperreal Bool
public section


/--
attribute generated:
- [path](?lemma=Hyperreal.NotInfinitesimal.is.Any_GeAbs)
- [comm](?lemma=Hyperreal.NotInfinitesimal.is.Any_GeAbs)
- [mp](?lemma=Hyperreal.NotInfinitesimal.is.Any_GeAbs)
- [mpr](?lemma=Hyperreal.NotInfinitesimal.is.Any_GeAbs)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (x : ℝ*) :
-- imply
  ¬x → 0 ↔ ∃ δ : ℝ⁺, |x| ≥ δ := by
-- proof
  rw [Infinitesimal.is.All_LtAbs]
  simp [NotAll.is.Any_Not]


-- created on 2025-12-09
-- updated on 2026-11-30
