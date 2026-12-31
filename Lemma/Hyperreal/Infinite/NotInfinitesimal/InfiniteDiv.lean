import Lemma.Hyperreal.InfiniteMul.Infinite.NotInfinitesimal
open Hyperreal Rat


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinite.NotInfinitesimal.InfiniteDiv)
- [mt](?lemma=Hyperreal.Infinitesimal.NotInfinite.InfiniteDiv)
-/
@[path, mt]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : ¬a → 0)
  (h_b : (b / a) → ∞) :
-- imply
  b → ∞ := by
-- proof
  if h_a_0 : a = 0 then
    subst h_a_0
    simp_all
  else
    have h_b := InfiniteMul.Infinite.NotInfinitesimal h_b h_a
    rwa [EqMulDiv.of.Ne_0 h_a_0] at h_b


-- created on 2025-12-20
-- updated on 2026-12-31
