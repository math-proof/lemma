import Lemma.Hyperreal.GtStdPart_0.Gt_0.FunctionNot_Infty.NotInfinitesimal
import Lemma.Hyperreal.Gt_0.GtStdPart_0
import Lemma.Hyperreal.NotInfiniteMul.of.NotInfinite.NotInfinite
import Lemma.Hyperreal.Infinitesimal.InfinitesimalMul.NotInfinitesimal
import Lemma.Hyperreal.StInv.eq.InvSt
import Lemma.Rat.Lt0Div.is.Lt0Mul
open Hyperreal Rat ArchimedeanClass


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : ¬a → 0)
  (h_b : ¬b → 0)
  (h_a_inf : ¬a → ∞)
  (h_b_inf : ¬b → ∞)
  (h : 0 < stdPart (a / b)) :
-- imply
  0 < stdPart (a * b)⁻¹ := by
-- proof
  rw [StInv.eq.InvSt]
  simp
  apply GtStdPart_0.Gt_0.FunctionNot_Infty.NotInfinitesimal
  ·
    apply NotInfinitesimalMul.NotInfinitesimal.NotInfinitesimal h_a h_b
  ·
    apply NotInfiniteMul.of.NotInfinite.NotInfinite h_a_inf h_b_inf
  ·
    apply Lt0Mul.of.Lt0Div
    apply Gt_0.GtStdPart_0 h


-- created on 2025-12-18
-- updated on 2027-01-01
