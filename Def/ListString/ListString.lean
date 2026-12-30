module
public import Def.Tactic.Attr.Basic
public import Def.ListString.ProdListSString
@[expose] public section


def List.mp (list : List String) : List String := list.decomposeOf [] (fun list _ => list.commutateIs "of") 1

def List.mpr (list : List String) : List String :=
  list.decomposeOf []
    (fun list _ =>
      let i := list.idxOf "is"
      let ⟨first, second⟩ := list.splitAt i
      first ++ "of" :: second.tail
    ) 1

partial def List.Not (list : List String) : List String :=
  if list.length == 1 then
    [list.head!.Not]
  else
    match list[1]! with
    | "eq"  =>
      list[0]! :: "ne" :: list.drop 2
    | "ne" =>
      list[0]! :: "eq" :: list.drop 2
    | "ou" =>
      let ⟨first, second⟩ := list.splitAt 1
      first.Not ++ second.tail.Not
    | _ =>
      panic! s!"Expected the operator 'eq' or 'ne', got: {list[1]!}"

/--
`[Section, …, Type1, Type2, "of", Givens] → [Section, …, Type1, "of", Givens]`:
drop the second conjunct segment of a conjunctive conclusion.
-/
def List.andLeftTokens (list : List String) : List String :=
  let (pre, rest) := list.splitAtOf
  -- pre length >= 4: Section + Type1 + Type2 + Type3
  if pre.length ≥ 4 then
    pre.dropLast.dropLast ++ rest
  else
    pre.dropLast ++ rest

/--
`[Section, …, Type1, Type2, "of", Givens] → [Section, …, Type2, "of", Givens]`:
drop the first conjunct segment of a conjunctive conclusion.
-/
def List.andRightTokens (list : List String) : List String :=
  let (pre, rest) := list.splitAtOf
  pre.dropLast.dropLast ++ [pre.getLast!] ++ rest

/--
`[Section, …, Type1, Type2, Type3, "of", Givens] → [Section, …, Type2, "of", Givens]`:
middle conjunct of a right-associative triple `A ∧ B ∧ C` (`And.right.left`).
-/
def List.andRightLeftTokens (list : List String) : List String :=
  if let ns :: _ :: "et" :: b :: "et" :: _ :: rest := list then ns :: b :: rest else
  let (pre, rest) := list.splitAtOf
  pre.dropLast.dropLast.dropLast ++ [pre.dropLast.getLast!] ++ rest

/--
`[Section, …, Type1, Type2, Type3, "of", Givens] → [Section, …, Type3, "of", Givens]`:
rightmost conjunct of a right-associative triple `A ∧ B ∧ C` (`And.right.right`).
-/
def List.andRightRightTokens (list : List String) : List String :=
  if let ns :: _ :: "et" :: _ :: "et" :: c :: rest := list then ns :: c :: rest else
  let (pre, rest) := list.splitAtOf
  pre.dropLast.dropLast.dropLast ++ [pre.getLast!] ++ rest
