module
public import Def.ListString.Name.Bool
@[expose] public section
open Lean


def List.left (list : List String) : Name :=
  list.disjunction true

def List.right (list : List String) : Name :=
  list.disjunction false
