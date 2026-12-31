import Lemma.Hyperreal.Infinite.is.InfinitesimalInv
import Lemma.Hyperreal.InfinitesimalMul.of.NotInfinite.Infinitesimal
open Hyperreal Rat


/--
attribute generated:
- [path](?lemma=Hyperreal.InfinitesimalDiv.NotInfinite.Infinite)
- [mt](?lemma=Hyperreal.Infinite.NotInfinitesimalDiv.Infinite)
- [mt 1](?lemma=Hyperreal.NotInfinite.NotInfinite.NotInfinitesimalDiv)

the hypotheses are arranged in the constructor order of division a / b
-/
@[path, mt, mt 1]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : ¬a → ∞)
  (h_b : b → ∞) :
-- imply
  (a / b) → 0 := by
-- proof
  rw [Div.eq.Mul_Inv]
  apply InfinitesimalMul.of.NotInfinite.Infinitesimal h_a
  apply InfinitesimalInv.of.Infinite h_b


-- created on 2025-12-20
-- updated on 2026-12-31
