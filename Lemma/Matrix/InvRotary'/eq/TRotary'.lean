import Lemma.Fin.RopeEven.ne.RopeOdd
import Lemma.Fin.Any_In_BraceRopeEven__RopeOdd
import Lemma.Fin.InjectiveRopeEven
import Lemma.Fin.InjectiveRopeOdd
import Lemma.Matrix.InvRotaryOn.eq.TRotaryOn.of.All_EqSum__Add.All_Any_In_Brace.All_Ne.Injective.Injective
import Lemma.Fin.Sum.eq.AddSumS
import Mathlib
import Def.FunctionFin_Real.Matrix_Fin_Real
open Fin Matrix Real
open scoped Matrix


/-- The interleaved rotary matrix is invertible with inverse its transpose. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (φ : Fin d → ℝ) :
-- imply
  (φ.rotary')⁻¹ = (φ.rotary')ᵀ := by
-- proof
  simpa [Function.rotary'] using
    InvRotaryOn.eq.TRotaryOn.of.All_EqSum__Add.All_Any_In_Brace.All_Ne.Injective.Injective
      (InjectiveRopeEven d) (InjectiveRopeOdd d) (RopeEven.ne.RopeOdd d)
      (Any_In_BraceRopeEven__RopeOdd d) Sum.eq.AddSumS φ


-- created on 2026-11-23
-- updated on 2026-12-10
