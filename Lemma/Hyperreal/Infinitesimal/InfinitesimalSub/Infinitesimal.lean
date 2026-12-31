import Lemma.Hyperreal.InfinitesimalAdd.Infinitesimal.Infinitesimal
open Hyperreal


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinitesimal.InfinitesimalSub.Infinitesimal)
- [mt 1](?lemma=Hyperreal.NotInfinitesimalSub.NotInfinitesimal.Infinitesimal)
constructor order of addition of (a - b) + b = a
-/
@[path, mt 1]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : (a - b) → 0)
  (h_b : b → 0) :
-- imply
  a → 0 := by
-- proof
  have := InfinitesimalAdd.Infinitesimal.Infinitesimal h_a h_b
  simp_all


-- created on 2025-12-10
-- updated on 2026-12-31
