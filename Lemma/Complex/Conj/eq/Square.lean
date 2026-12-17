import Lemma.Complex.Eq.Eq_Im.Eq_Re
import Notation.Algebra.Power
import Lemma.Complex.ExpMulIDivMul2Pi3.eq.Add_MulI
open Complex


/--
attribute generated:
- [path](?lemma=Complex.Conj.eq.Square)
- [comm](?lemma=Complex.Conj.eq.Square)
-/
@[path, comm]
private lemma main :
-- imply
  let ω := (I * (2 * π / 3)).exp
  ~ω = ω² := by
-- proof
  extract_lets ω
  simp only [ω]
  rw [ExpMulIDivMul2Pi3.eq.Add_MulI]
  set ω := ↑(-(1 / 2 : ℝ)) + I * ↑(√3 / 2 : ℝ)
  have hre : ω.re = -(1 / 2) := by
    simp only [ω, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have him : ω.im = √3 / 2 := by
    simp only [ω, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  apply Eq.Eq_Im.Eq_Re
  ·
    simp [pow_two, mul_re, conj_re, hre, him]
    ring_nf
    erw [Real.sq_sqrt (by norm_num)]
    ring
  ·
    simp [pow_two, mul_im, conj_im, hre, him]
    ring


-- created on 2026-08-31
-- updated on 2026-12-17
