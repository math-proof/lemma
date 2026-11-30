module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Hyperreal.Infinitesimal.is.All_LtAbs
open Hyperreal
public section


/--
attribute generated:
- [path](?lemma=Hyperreal.IsSt.is.All_LtAbs)
- [comm](?lemma=Hyperreal.IsSt.is.All_LtAbs)
- [mp](?lemma=Hyperreal.IsSt.is.All_LtAbs)
- [mpr](?lemma=Hyperreal.IsSt.is.All_LtAbs)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (x : ℝ*)
  (r : ℝ) :
-- imply
  ((x - r) → 0) ↔ ∀ δ : ℝ⁺, |x - r| < δ := by
-- proof
  rw [Infinitesimal.is.All_LtAbs]


-- created on 2025-12-08
-- updated on 2026-11-29
