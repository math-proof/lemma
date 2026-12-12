module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.Dichromatic
open SimpleGraph


/--
[DichromaticColorable.dichromaticNumber_eq_sInf](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Dichromatic.lean)
-/
@[path]
private lemma main
  {G : SimpleGraph V}
  {n : ℕ}
-- given
  (h : G.DichromaticColorable n) :
-- imply
  G.dichromaticNumber = sInf {n' : ℕ | G.DichromaticColorable n'} := by
-- proof
  rw [ENat.natCast_sInf, dichromaticNumber]
  exact ⟨_, h⟩

/--
[IsOrientation.of_edgeless](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Dichromatic.lean)
-/
@[path]
private lemma isOrientation_of_edgeless
  {G : SimpleGraph V}
-- given
  (hempty : ∀ u v, ¬ G.Adj u v) :
-- imply
  G.IsOrientation (fun _ _ => False) := by
-- proof
  refine ⟨fun u v h => absurd h (by simp), fun u v hadj => ?_⟩
  exact absurd hadj (hempty u v)

/--
[DichromaticColorable.of_edgeless](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Dichromatic.lean)
-/
@[path]
private lemma dichromaticColorable_of_edgeless
  {G : SimpleGraph V}
-- given
  (hempty : ∀ u v, ¬ G.Adj u v) :
-- imply
  G.DichromaticColorable 1 := by
-- proof
  intro D hD
  refine ⟨fun _ => 0, fun n f hdir => ?_⟩
  exact absurd (hD.1 _ _ (hdir.2 ⟨0, Nat.zero_lt_succ n⟩)) (hempty _ _)


-- created on 2026-10-20
-- updated on 2026-12-12
