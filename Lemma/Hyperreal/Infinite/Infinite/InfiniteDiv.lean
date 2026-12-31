import Lemma.Hyperreal.InfiniteMul.Infinite.Infinite
import Lemma.Hyperreal.NotInfinite
import Lemma.Rat.EqMul_Div.of.Ne_0
open Hyperreal Rat


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinite.Infinite.InfiniteDiv)
- [mt](?lemma=Hyperreal.NotInfinite.NotInfinite.InfiniteDiv)
-/
@[path, mt]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : a → ∞)
  (h_b : (b / a) → ∞) :
-- imply
  b → ∞ := by
-- proof
  if h_a_0 : a = 0 then
    subst h_a_0
    have := NotInfinite 0
    contradiction
  else
    have := InfiniteMul.Infinite.Infinite h_a h_b
    rwa [EqMul_Div.of.Ne_0 h_a_0] at this


-- created on 2025-12-20
-- updated on 2026-12-31
