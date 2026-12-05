/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Computability/Complexity.lean -/
module

public import Def.Computability.Complexity.Part3
public import Lemma.Nat.Complexity

public section

namespace MetaMathlibExt

open BitstringEncoding

example (b : Bool) : bitDecode (bitEncode b) = some b := Nat.Complexity.main

example (p : Bool × Bool) : bitDecode (bitEncode p) = some p := Nat.Complexity.main

example (l : List Bool) : bitDecode (bitEncode l) = some l := Nat.Complexity.main

example (l rest : List Bool) : undelimit (delimit l ++ rest) = some (l, rest) := by simp

example : undelimit [true] = none := rfl

example : undelimitBlocks [true, false] = none := rfl

example (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l := by
  exact undelimitBlocks_flatten_delimit l

example : ComplexityTheory.P = {L | ComplexityTheory.IsPolyTime L} := rfl

example : ComplexityTheory.coNP = {L | Lᶜ ∈ ComplexityTheory.NP} := rfl

end MetaMathlibExt
