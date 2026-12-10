module
public import Initialize.Tactic.Attr.Basic
public import Structure.Combinatorics.LinearPartition
open MetaMathlibExt


/--
[LinearPartition.ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/LinearPartition.lean)
-/
@[path]
private lemma ext
  [DecidableEq V]
  {G : SimpleGraph V}
  {k : ℕ}
  {P Q : LinearPartition G k}
-- given
  (h : P.blocks = Q.blocks) :
-- imply
  P = Q := by
-- proof
  cases P
  cases Q
  subst h
  rfl

/--
[LinearPartition.existsUniqueBlock](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/LinearPartition.lean)
-/
@[path]
private lemma existsUniqueBlock
  [DecidableEq V]
  {G : SimpleGraph V}
  {k : ℕ}
  {P : LinearPartition G k}
  {v : V} :
-- imply
  ∃! L, L ∈ P.blocks ∧ v ∈ L :=
-- proof
  P.covers v

/--
[LinearPartition.consecutive_mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/LinearPartition.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {G : SimpleGraph V}
  {k : ℕ}
  {P : LinearPartition G k}
  {L : List V}
-- given
  (hL : L ∈ P.blocks) :
-- imply
  List.IsChain (fun a b => ¬G.Adj a b) L :=
-- proof
  P.consecutive L hL


-- created on 2026-10-20
-- updated on 2026-12-10
