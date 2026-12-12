module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.Degeneracy
open SimpleGraph


/--
[IsDegenerateOn.mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Degeneracy.lean)
-/
@[path]
private lemma main
  [Finite V]
  {G : SimpleGraph V}
  {U : Set V}
  {k l : ℕ}
-- given
  (h : G.IsDegenerateOn U k)
  (hkl : k ≤ l) :
-- imply
  G.IsDegenerateOn U l := by
-- proof
  intro W hWne hWU
  obtain ⟨v, hvW, hv⟩ := h W hWne hWU
  exact ⟨v, hvW, hv.trans hkl⟩

/--
[IsDegenerateOn.of_subset](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Degeneracy.lean)
-/
@[path]
private lemma of_subset
  [Finite V]
  {G : SimpleGraph V}
  {U T : Set V}
  {k : ℕ}
-- given
  (h : G.IsDegenerateOn U k)
  (hTU : T ⊆ U) :
-- imply
  G.IsDegenerateOn T k := by
-- proof
  intro W hWne hWT
  exact h W hWne (hWT.trans hTU)

/--
[IsDegenerate.isDegenerateOn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Degeneracy.lean)
-/
@[path]
private lemma isDegenerateOn
  [Finite V]
  {G : SimpleGraph V}
  {U : Set V}
  {k : ℕ}
-- given
  (h : G.IsDegenerate k) :
-- imply
  G.IsDegenerateOn U k :=
-- proof
  of_subset h (Set.subset_univ U)


-- created on 2026-10-20
-- updated on 2026-12-12
