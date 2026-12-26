module
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LucasLehmer
public import Theorem.NumberTheory.LucasLehmerAcceptableSeed.Part2
public import Instance.One.LucasLehmerSeed_X
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_nontrivial (s₁ : ℤ) (q : ℕ) [Fact (1 < q)] :
    Nontrivial (lucasLehmerSeed_X s₁ q) :=
  ⟨⟨0, 1, ne_of_apply_ne Prod.fst zero_ne_one⟩⟩

end MetaMathlibExt
