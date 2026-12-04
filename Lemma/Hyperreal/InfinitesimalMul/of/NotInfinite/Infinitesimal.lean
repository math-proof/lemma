import Lemma.Hyperreal.InfinitesimalMul.of.Infinitesimal.NotInfinite
open Hyperreal Nat


/--
attribute generated:
- [path](?lemma=Hyperreal.InfinitesimalMul.of.NotInfinite.Infinitesimal)
- [mt 1](?lemma=Hyperreal.InfinitesimalMul.of.NotInfinite.Infinitesimal)

the hypotheses are arranged in the constructor order of multiplication a * b
-/
@[path, mt 1]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : ¬a → ∞)
  (h_b : b → 0) :
-- imply
  (a * b) → 0 := by
-- proof
  rw [mul_comm]
  apply InfinitesimalMul.of.Infinitesimal.NotInfinite h_b h_a


-- created on 2025-12-20
-- updated on 2026-12-04
