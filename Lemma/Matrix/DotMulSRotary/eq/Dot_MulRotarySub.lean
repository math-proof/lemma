import Def.FunctionFin_Real.Matrix_Fin_Real
import Lemma.Fin.Any_In_BraceCastAdd__NatAdd
import Lemma.Fin.CastAdd.ne.NatAdd
import Lemma.Fin.InjectiveNatAdd
import Lemma.Matrix.DotMulVecSRotaryOn.eq.Dot_MulVecRotaryOnSub.All_Eq_AddSumS_Get_Get.All_Any_In_BraceGetS.All_NeGetS.Injective.Injective
import Lemma.Real.Sum.eq.Add_Sum
open Fin Matrix Real
open scoped Matrix


/--
Half-split rotations collapse to relative angles under the dot product:
\((R_\alpha q) \cdot (R_\beta k) = q \cdot (R_{\beta - \alpha} k)\).

The interleaved counterpart is
[the same identity](?lemma=Matrix.DotMulSRotary'.eq.Dot_MulRotary'Sub).
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ)
  (q k : Fin (d + d) → ℝ) :
-- imply
  α.rotary *ᵥ q ⬝ᵥ β.rotary *ᵥ k =
    q ⬝ᵥ (β - α).rotary *ᵥ k := by
-- proof
  simpa [Function.rotary] using
    DotMulVecSRotaryOn.eq.Dot_MulVecRotaryOnSub.All_Eq_AddSumS_Get_Get.All_Any_In_BraceGetS.All_NeGetS.Injective.Injective
      (Fin.castAdd_injective d d) (InjectiveNatAdd d) CastAdd.ne.NatAdd Any_In_BraceCastAdd__NatAdd
      (Sum.eq.Add_Sum (d := d)) α β q k


-- created on 2026-11-27
-- updated on 2026-12-11