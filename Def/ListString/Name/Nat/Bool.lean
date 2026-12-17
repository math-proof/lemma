module
public import Def.ListString.ListString
@[expose] public section
open Lean


def List.mt (list : List String) (constructorOrder : Bool := false) (index : ℕ := 0) : Name :=
  let i := list.idxOf "of"
  let ⟨first, ofPart⟩ := list.splitAt i
  let domain := first[0]!
  let first := first.tail
  let of := ofPart[0]!
  let ofPart := ofPart.tail.parseInfixSegments
  let i := if constructorOrder then ofPart.length - 1 - index else index
  let (first, ofPart) := (ofPart[i]!, ofPart.set i first.Not)
  (domain :: first.Not ++ of :: ofPart.flatten).foldl Name.str default
