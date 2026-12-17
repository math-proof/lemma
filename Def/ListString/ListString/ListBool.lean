module
public import Def.Tactic.Attr.Basic
public import Def.ListString.ListString
@[expose] public section


def List.comm.is (list : List String) (parity : List Bool) : List String :=
  list.decomposeOf parity fun list _ =>
    let i := list.idxOf "is"
    let ⟨lhs, rhs⟩ := list.splitAt i
    let lhs := lhs.transformPrefix
    let rhs := rhs.tail.transformPrefix
    lhs ++ "is" :: rhs

def List.is.comm (list : List String) (parity : List Bool) : List String :=
  list.decomposeOf parity fun list _ =>
    let i := list.idxOf "is"
    let ⟨lhs, rhs⟩ := list.splitAt i
    let lhs := lhs.transformPrefix
    let rhs := rhs.tail.transformPrefix
    rhs ++ "is" :: lhs

def List.is.mt (list : List String) (parity : List Bool := []) : List String :=
  list.decomposeOf parity fun list _ =>
    let i := list.idxOf "is"
    let ⟨lhs, rhs⟩ := list.splitAt i
    let lhs := lhs.Not
    let rhs := rhs.tail.Not
    lhs ++ "is" :: rhs
