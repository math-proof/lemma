import Lemma.Complex.ExpMulI.eq.AddCos_MulISin
import Lemma.Complex.Expr.eq.AddRe_MulIIm
import Lemma.Bool.Eq.Eq.Eq
import Lemma.Nat.Mul_Add.eq.AddMulS
import Lemma.Complex.MulNorm_CosArg.eq.Re
import Lemma.Complex.MulNorm_SinArg.eq.Im
open Bool Complex Nat


@[path]
private lemma main
  {z : ℂ} :
-- imply
  z = ‖z‖ * (I * arg z).exp := by
-- proof
  rw [ExpMulI.eq.AddCos_MulISin]
  apply Eq.Eq.Eq.eq_of_common_value (f := fun z _ => ↑z.re + I * ↑z.im) (h_a := (Expr.eq.AddRe_MulIIm (z := z)).symm)
  rw [Mul_Add.eq.AddMulS]
  apply Eq.Eq_Im.Eq_Re
  simp at *
  have h_Eq : (z.arg : ℂ).cos.re = z.arg.cos := by
    simp [Real.cos]
  rw [h_Eq]
  apply Re.eq.MulNorm_CosArg (z := z)
  simp at *
  have h_Eq : (z.arg : ℂ).sin.re = z.arg.sin := by
    simp [Real.sin]
  rw [h_Eq]
  apply Im.eq.MulNorm_SinArg (z := z)


-- created on 2018-07-26
-- updated on 2026-12-17
