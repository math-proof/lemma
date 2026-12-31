import Lemma.Hyperreal.InfiniteMul.NotInfinitesimal.Infinite
import Lemma.Hyperreal.Infinitesimal.is.InfiniteInv
open Hyperreal Rat


/--
attribute generated:
- [path](?lemma=Hyperreal.InfiniteDiv.NotInfinitesimal.Infinitesimal)
- [mt](?lemma=Hyperreal.Infinitesimal.NotInfiniteDiv.Infinitesimal)
the hypotheses are arranged in the constructor order of division a / b
-/
@[path, mt]
private lemma main
  [NeZero (b : ℝ*)]
  {a : ℝ*}
-- given
  (h_a : ¬a → 0)
  (h_b : b → 0) :
-- imply
  (a / b) → ∞ := by
-- proof
  rw [Div.eq.Mul_Inv]
  apply InfiniteMul.NotInfinitesimal.Infinite h_a
  apply InfiniteInv.of.Infinitesimal h_b


-- created on 2026-07-26
-- updated on 2026-12-31
