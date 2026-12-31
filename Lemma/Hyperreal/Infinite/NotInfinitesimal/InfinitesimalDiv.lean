import Lemma.Hyperreal.Infinite.is.InfinitesimalInv
import Lemma.Hyperreal.Infinitesimal.InfinitesimalMul.NotInfinitesimal
import Lemma.Rat.Div.eq.Mul_Inv
open Hyperreal Rat


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinite.NotInfinitesimal.InfinitesimalDiv)
- [mt](?lemma=Hyperreal.Infinitesimal.NotInfinite.InfinitesimalDiv)
- [mt 1](?lemma=Hyperreal.NotInfinitesimalDiv.NotInfinitesimal.NotInfinite)
-/
@[path, mt, mt 1]
private lemma main
  [NeZero (b : ℝ*)]
  {a : ℝ*}
-- given
  (h_a : ¬a → 0)
  (h_b : (a / b) → 0) :
-- imply
  b → ∞ := by
-- proof
  contrapose! h_b
  rw [Div.eq.Mul_Inv]
  apply not_lt.mp
  apply NotInfinitesimalMul.NotInfinitesimal.NotInfinitesimal h_a
  apply NotInfinitesimalInv.of.NotInfinite (not_lt.mpr h_b)


-- created on 2025-12-19
-- updated on 2026-12-31
