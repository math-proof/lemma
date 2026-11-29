module

public import Instance.Analysis.Section_2_2.Part2
public import Theorem.Nat.Eq0Add
public import Theorem.Nat.Eq_Add
public import Theorem.Nat.EqAdd1
public import Theorem.Nat.EqAdd2
public import Theorem.Nat.Eq_Add0
public import Theorem.Nat.AddEqAdd
public import Theorem.Nat.EqAddAdd
public import Theorem.Nat.Eq.of.Add
public import Theorem.Nat.IsPos.is.Ne_0
public import Theorem.Nat.IsPosAdd.of.IsPos
public import Theorem.Nat.Add.of.IsPos
public import Theorem.Nat.Eq_0.Eq_0.of.EqAdd_0
public import Theorem.Nat.Le.is.Any_Eq_Add
public import Theorem.Nat.Lt.is.Any_Eq_AddAndNe
public import Theorem.Nat.GeIffLe
public import Theorem.Nat.GtIffLt
public import Theorem.Nat.Le.of.Lt_Nat_le_of_lt
public import Theorem.Nat.Le.is.LtOrEq
public import Theorem.Nat.Le_Nat_le_refl
public import Theorem.Nat.Le.of.Le.Le_Nat_le_trans
public import Theorem.Nat.Ge.is.Add.ge.Add
public import Theorem.Nat.Le.is.Add.le.Add
public import Theorem.Nat.IffLeLeAdd
public import Theorem.Nat.Ne_Nat_ne_of_lt
public import Theorem.Nat.Ne_Nat_ne_of_gt
public import Theorem.Nat.False_Nat_not_lt_of_gt
public import Theorem.Nat.False.of.Lt
public import Theorem.Nat.Lt.of.Lt.Le_Nat_lt_of_le_of_lt
public import Abbrev.Analysis.Section_2_2_api
@[expose] public section

namespace Chapter2

/-- (Not from textbook) `Nat` can be given the structure of a commutative additive monoid. -/
instance Nat.addCommMonoid : AddCommMonoid Nat where
  add_assoc a b c := by
    have hz : (Nat.zero : Nat) = 0 := rfl
    induction a with
    | zero => rw [hz, Nat.zero_add, Nat.zero_add]
    | succ a ih => rw [Nat.succ_add, Nat.succ_add, ih, Nat.succ_add]
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec

/-- (Not from textbook) `Nat` has the structure of a linear ordering. -/
instance Nat.instLinearOrder : LinearOrder Nat where
  le_refl := Nat.le_refl
  le_trans a b c hab hbc := Nat.le_trans hab hbc
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Nat.le_of_lt h, ?_⟩
      intro hba
      exact Nat.not_lt_self (Nat.lt_of_le_of_lt hba h)
    · rintro ⟨hab, hba⟩
      rw [Nat.lt_iff, ← Nat.le_iff]
      refine ⟨hab, ?_⟩
      intro h
      subst h
      exact hba (Nat.le_refl a)
  le_antisymm a b hab hba := by
    rw [Nat.le_iff] at hab hba
    obtain ⟨d, hd⟩ := hab
    obtain ⟨e, he⟩ := hba
    have : a + (d + e) = a + 0 := by
      rw [← add_assoc, ← hd, he, Nat.add_zero]
    obtain ⟨hd0, _⟩ := Nat.add_eq_zero _ _ (Nat.add_left_cancel this)
    rw [hd, hd0, Nat.add_zero]
  le_total a b := by
    induction a generalizing b with
    | zero =>
      left
      rw [Nat.le_iff]
      exact ⟨b, (Nat.zero_add b).symm⟩
    | succ a ih =>
      rcases ih b with hab | hba
      · rw [Nat.le_iff] at hab
        obtain ⟨k, hk⟩ := hab
        cases k with
        | zero =>
          right
          have hz : (Nat.zero : Nat) = 0 := rfl
          rw [hk, hz, Nat.add_zero, Nat.le_iff]
          exact ⟨0++, ((Nat.add_succ a 0).trans (congrArg (fun n => n++) (Nat.add_zero a))).symm⟩
        | succ k =>
          left
          rw [Nat.le_iff]
          exact ⟨k, by rw [hk, Nat.add_succ, Nat.succ_add]⟩
      · right
        rw [Nat.le_iff] at hba ⊢
        obtain ⟨k, hk⟩ := hba
        refine ⟨k++, ?_⟩
        rw [hk, ← Nat.add_succ]
  toDecidableLE := decidableRel

instance Nat.isOrderedAddMonoid : IsOrderedAddMonoid Nat where
  add_le_add_left a b hab c := (Nat.add_le_add_right a b c).mp hab

end Chapter2
