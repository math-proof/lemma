module
public import Theorem.Analysis.Section_3_5.Part9
@[expose] public section


namespace Chapter3

/-- Connections with Mathlib's {lean}`Fin n` -/
noncomputable abbrev SetTheory.Set.Fin.Fin_equiv_Fin [SetTheory] (n:ℕ) : Fin n ≃ _root_.Fin n := {
  toFun m := _root_.Fin.mk m (toNat_lt m)
  invFun m := Fin_mk n m.val m.isLt
  left_inv m := (toNat_spec m).2.symm
  right_inv m := by simp
}

end Chapter3
