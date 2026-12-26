module
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LucasLehmer
public import Theorem.NumberTheory.LucasLehmerAcceptableSeed.Part4
public import Instance.AddGroupWithOne.LucasLehmerSeed_X
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_charP (s₁ : ℤ) (q : ℕ) :
    CharP (lucasLehmerSeed_X s₁ q) q where
  cast_eq_zero_iff x := by
    convert! ZMod.natCast_eq_zero_iff x q
    exact ⟨congr_arg Prod.fst, fun hx => lucasLehmerSeed_X_ext hx (by simp)⟩

end MetaMathlibExt
