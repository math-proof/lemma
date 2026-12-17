module
public import Batteries.Data.String
@[expose] public section


def String.replaceFirst (s : String) (old new : String) : String :=
  match s.findSubstr? old with
  | none => s
  | some ⟨_, startPos, stopPos⟩ =>
    let before : Substring.Raw := ⟨s, 0, startPos⟩
    let after : Substring.Raw := ⟨s, stopPos, s.rawEndPos⟩
    before.toString ++ new ++ after.toString
