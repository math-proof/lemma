import Lemma.Hyperreal.InfinitesimalAdd.of.Infinitesimal.Infinitesimal
import Lemma.Hyperreal.InfinitesimalSub
open Hyperreal


/--
constructor order of substraction of a - (a - b) = b

attribute generated:
- [path](?lemma=Hyperreal.Infinitesimal.of.Infinitesimal.InfinitesimalSub)
- [mt](?lemma=Hyperreal.Infinitesimal.of.Infinitesimal.InfinitesimalSub)
-/
@[path, mt]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : a → 0)
  (h_b : (a - b) → 0) :
-- imply
  b → 0 := by
-- proof
  have h_b := InfinitesimalSub.comm.mp h_b
  have := InfinitesimalAdd.of.Infinitesimal.Infinitesimal h_a h_b
  simp_all


-- created on 2025-12-10
-- updated on 2025-12-20
