module
public import Theorem.Combinatorics.Enumerative.Partition.TwoDistantPolarized.Part9
public import Def.Nat.Type
@[expose] public section
open MetaMathlibExt.TwoDistantPolarized


noncomputable def Nat.e2 (n : ℕ) :
    MetaMathlibExt.TwoDistantPolarized.Omega n ≃ Nat.Bset n := {
  toFun := fun y => ⟨ofList (polyParts y.1) (polyParts_pos y.1) (by rw [sum_polyParts]; exact y.2.2),
    polyParts_polarized y.1 y.2.1⟩
  invFun := fun x => ⟨invB x.1, invB_pairwise x.1, invB_sum x.1 x.2.1 x.2.2⟩
  left_inv := fun y => by
    apply Subtype.ext
    dsimp only
    exact invB_of_parts _ y.1 y.2.1 rfl
  right_inv := fun x => by
    apply Subtype.ext
    apply Nat.Partition.ext
    dsimp only
    exact polyParts_invB x.1 x.2.1 x.2.2
}
