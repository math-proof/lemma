import Lemma.Fin.Any_In_BraceRopeEven__RopeOdd
import Lemma.Fin.InjectiveRopeEven
import Lemma.Fin.InjectiveRopeOdd
import Lemma.Fin.RopeEven.ne.RopeOdd
import Lemma.Fin.Sum.eq.AddSumS
import Lemma.Matrix.MulT_RotaryOn.eq.RotaryOn__Sub.of.All_EqSum__Add.All_OrAnyS_Eq.All_Ne.Injective.Injective
import Def.FunctionFin_Real.Matrix_Fin_Real
open Fin Matrix
open scoped Matrix


private lemma surj
  {d : ℕ} :
-- imply
  ∀ i : Fin (d + d), (∃ t, stepEven t = i) ∨ ∃ t, stepOdd t = i := by
-- proof
  intro i
  obtain ⟨t, ht | ht⟩ := Any_In_BraceRopeEven__RopeOdd d i
  ·
    exact Or.inl ⟨t, by simpa [eq_comm] using ht⟩
  ·
    exact Or.inr ⟨t, by simpa [eq_comm] using ht⟩

/-- Left-transposing an interleaved rotation multiplies the angles:
`(R' α)ᵀ * R' β = R' (β - α)`. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ) :
-- imply
  (α.rotary')ᵀ * β.rotary' = (β - α).rotary' := by
-- proof
  simpa [Function.rotary'] using
    MulT_RotaryOn.eq.RotaryOn__Sub.of.All_EqSum__Add.All_OrAnyS_Eq.All_Ne.Injective.Injective
      (InjectiveRopeEven d) (InjectiveRopeOdd d) (RopeEven.ne.RopeOdd d) surj Sum.eq.AddSumS α β


-- created on 2026-11-28
-- updated on 2026-12-11
