import Lemma.Fin.Any_In_BraceRopeEven__RopeOdd
import Lemma.Fin.InjectiveRopeEven
import Lemma.Fin.InjectiveRopeOdd
import Lemma.Fin.RopeEven.ne.RopeOdd
import Lemma.Fin.Sum.eq.AddSumS
import Lemma.Matrix.DotMulVecSRotaryOn.eq.Dot_MulVecRotaryOnSub.All_Eq_AddSumS_Get_Get.All_Any_In_BraceGetS.All_NeGetS.Injective.Injective
import Def.FunctionFin_Real.Matrix_Fin_Real
open Fin Matrix Real
open scoped Matrix


/--
Interleaved rotations collapse to relative angles under the dot product:
\((R_\alpha q) \cdot (R_\beta k) = q \cdot (R_{\beta - \alpha} k)\).
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ)
  (q k : Fin (d + d) → ℝ) :
-- imply
  α.rotary' *ᵥ q ⬝ᵥ β.rotary' *ᵥ k =
    q ⬝ᵥ (β - α).rotary' *ᵥ k := by
-- proof
  simpa [Function.rotary'] using
    DotMulVecSRotaryOn.eq.Dot_MulVecRotaryOnSub.All_Eq_AddSumS_Get_Get.All_Any_In_BraceGetS.All_NeGetS.Injective.Injective
      (InjectiveRopeEven d) (InjectiveRopeOdd d) (RopeEven.ne.RopeOdd d)
      (Any_In_BraceRopeEven__RopeOdd d) Sum.eq.AddSumS α β q k


-- created on 2026-11-27
-- updated on 2026-12-11