import Lemma.Fin.Any_In_BraceCastAdd__NatAdd
import Lemma.Fin.CastAdd.ne.NatAdd
import Lemma.Fin.InjectiveNatAdd
import Lemma.Matrix.EqRotaryOn__01.of.All_Any_In_Brace.All_Ne.Injective.Injective
import Def.FunctionFin_Real.Matrix_Fin_Real
open Fin Matrix


/-- The rotary matrix at zero angle is the identity matrix. -/
@[path]
private lemma main
  {d : ℕ} :
-- imply
  (0 : Fin d → ℝ).rotary = 1 := by
-- proof
  simpa [Function.rotary] using
    EqRotaryOn__01.of.All_Any_In_Brace.All_Ne.Injective.Injective (castAdd_injective d d) (InjectiveNatAdd d)
      CastAdd.ne.NatAdd Any_In_BraceCastAdd__NatAdd


-- created on 2026-11-25
-- updated on 2026-12-11
