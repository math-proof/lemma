import Lemma.Hyperreal.Infinitesimal.is.All_LtAbs
import Lemma.Hyperreal.NotInfinite.is.Any_LeAbs
open Hyperreal


/--
attribute generated:
- [path](?lemma=Hyperreal.NotInfinite.of.Infinitesimal)
- [mt](?lemma=Hyperreal.NotInfinite.of.Infinitesimal)
-/
@[path, mt]
private lemma main
  {x : ℝ*}
-- given
  (h : x → 0) :
-- imply
  ¬x → ∞ := by
-- proof
  rw [NotInfinite.is.Any_LeAbs]
  use 1
  simp
  have h := All_LtAbs.of.Infinitesimal h
  have h := h 1
  simp at h
  linarith


-- created on 2025-12-16
