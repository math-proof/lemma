module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Graph.GraphMinor
open MetaMathlibExt


/--
[IsMinor.refl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Graph/GraphMinor.lean)
-/
@[path]
private lemma isMinor_refl
  {G : FinGraph} :
-- imply
  IsMinor G G :=
-- proof
  Relation.ReflTransGen.refl

/--
[IsMinor.trans](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Graph/GraphMinor.lean)
-/
@[path]
private lemma isMinor_trans
  {H K G : FinGraph} :
-- imply
  IsMinor H K → IsMinor K G → IsMinor H G :=
-- proof
  Relation.ReflTransGen.trans

/--
[IsMinor.of_step](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Graph/GraphMinor.lean)
-/
@[path]
private lemma isMinor_of_step
  {H G : FinGraph}
-- given
  (h : MinorStep H G) :
-- imply
  IsMinor H G :=
-- proof
  Relation.ReflTransGen.single h

/--
[IsMinor.of_iso](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Graph/GraphMinor.lean)
-/
@[path]
private lemma main
  {H G : FinGraph}
-- given
  (e : SimpleGraph.Iso H.G G.G) :
-- imply
  IsMinor H G :=
-- proof
  isMinor_of_step (MinorStep.iso H G e)


-- created on 2026-10-20
-- updated on 2026-12-10
