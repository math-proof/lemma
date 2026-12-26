module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
@[expose] public section


namespace MetaMathlibExt

instance finAddCyclic (M : ℕ) [NeZero M] : IsAddCyclic (Fin M) := by
  obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  exact ZMod.instIsAddCyclic (M' + 1)

end MetaMathlibExt
