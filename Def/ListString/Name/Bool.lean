module
public import Def.Data.String.String
@[expose] public section
open Lean


def List.disjunction (list : List String) (left : Bool := true): Name :=
  let i := list.idxOf "of"
  let ⟨first, ofPart⟩ := list.splitAt i
  let of := ofPart[0]!
  let disjunctions := ofPart.tail
  let rest := disjunctions.tail
  let disjunction := disjunctions[0]!
  let intro :=
    if disjunction.startsWith "Or" then
      let disjunction := (disjunction.drop 2).toString
      let index := (disjunction.find 'S').offset.byteIdx
      let left := disjunction.eraseIdx index
      left :: rest
    else if disjunctions[1]! == "ou" then
      if left then
        disjunctions.take 1
      else
        disjunctions.drop 2
    else
      panic! s!"Expected 'Or' / 'ou' as the disjunction, got: {ofPart}"
  (first ++ of :: intro).foldl Name.str default
