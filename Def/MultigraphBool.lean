module
public import Structure.Combinatorics.IsogenyVolcano
@[expose] public section


def depthOneGraph : Multigraph Bool where
  edgeMult
    | false, false => 2
    | false, true => 1
    | true, false => 1
    | true, true => 0
  symm := by
    intro v w
    cases v <;> cases w <;> rfl
