module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.Bridgeless
open SimpleGraph


/--
[isBridgeless_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Bridgeless.lean)
-/
@[path]
private lemma main
  {G : SimpleGraph V} :
-- imply
  G.IsBridgeless ↔ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e :=
-- proof
  Iff.rfl

/--
[IsBridgeless.mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Bridgeless.lean)
-/
@[path]
private lemma mk
  {G : SimpleGraph V}
-- given
  (h : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
-- imply
  G.IsBridgeless :=
-- proof
  h

/--
[IsBridgeless.not_isBridge](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Bridgeless.lean)
-/
@[path]
private lemma not_isBridge
  {G : SimpleGraph V}
  {e : Sym2 V}
-- given
  (h : G.IsBridgeless)
  (he : e ∈ G.edgeSet) :
-- imply
  ¬ G.IsBridge e :=
-- proof
  h e he

/--
[isBridgeless_bot](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Bridgeless.lean)
-/
@[path]
private lemma isBridgeless_bot :
-- imply
  (⊥ : SimpleGraph V).IsBridgeless := by
-- proof
  intro e he
  simp at he


-- created on 2026-10-20
-- updated on 2026-12-12
