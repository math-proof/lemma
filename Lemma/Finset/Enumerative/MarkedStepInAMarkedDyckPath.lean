module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.MarkedStepInAMarkedDyckPath.Part2
open MetaMathlibExt


/--
[MarkedDyckPath.size_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MarkedStepInAMarkedDyckPath.lean)
-/
@[path]
private lemma main
  {P : MarkedDyckPath} :
-- imply
  P.pathSize = markedDyckCountN P.steps + 2 * markedDyckCountNstar P.steps := by
-- proof
  unfold MarkedDyckPath.pathSize
  have h := P.balanced
  omega


-- created on 2026-10-20
-- updated on 2026-12-10
