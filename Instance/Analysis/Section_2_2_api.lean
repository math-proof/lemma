module

public import Mathlib
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
public import Instance.LT.Nat
public import Instance.DecidableRel.Le
public import Lemma.Nat.Eq0Add
public import Lemma.Nat.Eq_Add
public import Lemma.Nat.EqAdd1
public import Lemma.Nat.EqAdd2
public import Lemma.Nat.Eq_Add0
public import Lemma.Nat.AddEqAdd
public import Lemma.Nat.EqAddAdd
public import Lemma.Nat.Eq.of.Add
public import Lemma.Nat.IsPos.is.Ne_0
public import Lemma.Nat.IsPosAdd.of.IsPos
public import Lemma.Nat.Add.of.IsPos
public import Lemma.Nat.Eq_0.Eq_0.of.EqAdd_0
public import Lemma.Nat.Le.is.Any_Eq_Add
public import Lemma.Nat.Lt.is.Any_Eq_AddAndNe
public import Lemma.Nat.GeIffLe
public import Lemma.Nat.GtIffLt
public import Lemma.Nat.Le.of.Lt_Nat_le_of_lt
public import Lemma.Nat.Le.is.LtOrEq
public import Lemma.Nat.Le_Nat_le_refl
public import Lemma.Nat.Le.of.Le.Le_Nat_le_trans
public import Lemma.Nat.Ge.is.Add.ge.Add
public import Lemma.Nat.Le.is.Add.le.Add
public import Lemma.Nat.IffLeLeAdd
public import Lemma.Nat.Ne_Nat_ne_of_lt
public import Lemma.Nat.Ne_Nat_ne_of_gt
public import Lemma.Nat.False_Nat_not_lt_of_gt
public import Lemma.Nat.False.of.Lt
public import Lemma.Nat.Lt.of.Lt.Le_Nat_lt_of_le_of_lt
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
