module

public import Mathlib
public import Def.Analysis.Section_3_1.Part2
public import Instance.NatCast.Nat
public import Instance.Coe.Nat.Nat
public import Instance.NatCast.Object
public import Instance.OfNat.Object.Type
public import Instance.Coe.Set.Set_Object
public import Instance.OfNat.Nat.Type
public import Lemma.Set.Subset.of.Subset.Subset_SetTheory_Set_subset_trans
public import Lemma.Set.In_Inter.is.InAndIn
public import Abbrev.Analysis.Section_3_1_order
@[expose] public section

namespace Chapter3

universe u v

variable [SetTheory]

open SetTheory

open SetTheory.Set

/-- `≤` on sets is inclusion. -/
instance SetTheory.Set.instLE : LE Set where
  le X Y := X ⊆ Y

/-- Inclusion is a meet-semilattice whose meet is intersection. -/
instance SetTheory.Set.instSemilatticeInf : SemilatticeInf Set where
  le_refl X x hx := hx
  le_trans A B C hAB hBC := subset_trans (A := A) (B := B) (C := C) hAB hBC
  le_antisymm A B hAB hBA := by
    apply extensionality
    intro x
    exact ⟨hAB x, hBA x⟩
  inf A B := A ∩ B
  inf_le_left A B x hx :=
    ((_root_.Set.In_Inter.is.InAndIn (x := x) (X := A) (Y := B)).mp hx).1
  inf_le_right A B x hx :=
    ((_root_.Set.In_Inter.is.InAndIn (x := x) (X := A) (Y := B)).mp hx).2
  le_inf A B C hAB hAC x hx :=
    (_root_.Set.In_Inter.is.InAndIn (x := x) (X := B) (Y := C)).mpr ⟨hAB x hx, hAC x hx⟩

/-- Sets have a minimal element. -/
instance SetTheory.Set.instOrderBot : OrderBot Set where
  bot := ∅
  bot_le _ x hx := absurd hx (emptyset_mem x)

end Chapter3
