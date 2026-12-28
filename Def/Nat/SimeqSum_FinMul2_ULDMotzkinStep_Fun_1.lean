module
public import Abbrev.Combinatorics.Enumerative.ULDMotzkinNumberOfRankR
@[expose] public section
open MetaMathlibExt


/-- Colored Motzkin steps as `(u,l,d)`-Motzkin steps of rank `1` with one up color, `2 * n`
level colors, and one down color. -/
def Nat.motzkinStepEquiv (n : ℕ) :
    Sum Bool (Fin (2 * n)) ≃ ULDMotzkin.ULDMotzkinStep 1 (fun _ => 1) (2 * n) (fun _ => 1) :=
  { toFun := Sum.elim (fun b => if b then Sum.inl ⟨0, 0⟩ else Sum.inr (Sum.inr ⟨0, 0⟩))
      (fun j => Sum.inr (Sum.inl j))
    invFun := fun s => match s with
      | Sum.inl _ => Sum.inl true
      | Sum.inr (Sum.inl j) => Sum.inr j
      | Sum.inr (Sum.inr _) => Sum.inl false
    left_inv := fun y => by
      rcases y with (_ | _) | _ <;> rfl
    right_inv := fun s => by
      rcases s with ⟨j, c⟩ | j | ⟨j, c⟩
      · obtain rfl := Subsingleton.elim j 0
        obtain rfl := Subsingleton.elim c 0
        rfl
      · rfl
      · obtain rfl := Subsingleton.elim j 0
        obtain rfl := Subsingleton.elim c 0
        rfl }
