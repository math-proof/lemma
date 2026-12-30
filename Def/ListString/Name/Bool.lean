module
public import Def.ListString.ProdListSString
public import Def.Data.String.String
@[expose] public section
open Lean


def List.disjunction (list : List String) (left : Bool := true): Name :=
  let (first, ofPart) := list.splitImplication
  let legacy := ofPart.head? == some "of"
  let disjunctions := if legacy then ofPart.tail else ofPart
  let rest := disjunctions.tail
  let disjunction := disjunctions[0]!
  let intro :=
    if disjunction.startsWith "Or" then
      let disjunction := (disjunction.drop 2).toString
      let index := (disjunction.find 'S').offset.byteIdx
      let left := disjunction.eraseIdx index
      left :: rest
    else if disjunctions[1]? == some "ou" then
      if left then
        disjunctions.take 1 ++ disjunctions.drop 3
      else
        disjunctions.drop 2
    else
      panic! s!"Expected 'Or' / 'ou' as the disjunction, got: {ofPart}"
  (first ++ (if legacy then ["of"] else []) ++ intro).foldl Name.str default
