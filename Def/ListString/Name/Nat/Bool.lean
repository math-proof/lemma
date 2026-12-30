module
public import Def.ListString.ListString
@[expose] public section
open Lean


def List.mt (list : List String) (constructorOrder : Bool := false) (index : ℕ := 0) : Name :=
  let (first, rest) := list.splitImplication
  let domain := first.headD ""
  let conclusion := first.tail
  let legacy := rest.head? == some "of"
  let separator := if legacy then ["of"] else []
  let premises := (if legacy then rest.tail else rest).parseInfixSegments
  if conclusion.isEmpty || index ≥ premises.length then default else
    let i := if constructorOrder then premises.length - 1 - index else index
    let rest := premises.set i conclusion.Not
    (domain :: premises[i]!.Not ++ separator ++ rest.flatten).foldl Name.str default
