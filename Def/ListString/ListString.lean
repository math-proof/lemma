module
public import Def.Tactic.Attr.Basic

@[expose] public section

def List.mp (list : List String) : List String := list.decomposeOf [] (fun list _ => list.commutateIs "of") 1
