module
public import Instance.Analysis.Section_2_3
@[expose] public section


namespace Chapter2

/-- Definition 2.3.11 (Exponentiation for natural numbers) -/
abbrev Nat.pow (m n: Nat) : Nat := Nat.recurse (fun _ prod ↦ prod * m) 1 n

end Chapter2
