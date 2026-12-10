module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.ListColoring
open SimpleGraph


/--
[IsListColorable.mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/ListColoring.lean)
-/
@[path]
private lemma mono
  {G : SimpleGraph V}
  {q r : ℕ}
-- given
  (hG : G.IsListColorable q)
  (hqr : q ≤ r) :
-- imply
  G.IsListColorable r := by
-- proof
  intro C _ lists hlists
  exact hG C lists fun v => hqr.trans (hlists v)

/--
[IsListColorable.colorable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/ListColoring.lean)
-/
@[path]
private lemma main
  {G : SimpleGraph V}
  {q : ℕ}
-- given
  (hG : G.IsListColorable q) :
-- imply
  G.Colorable q := by
-- proof
  let lists (_ : V) : Finset (Fin q) := Finset.univ
  obtain ⟨color, _⟩ := hG (Fin q) lists (by simp [lists])
  exact ⟨color⟩


-- created on 2026-10-20
-- updated on 2026-12-10
