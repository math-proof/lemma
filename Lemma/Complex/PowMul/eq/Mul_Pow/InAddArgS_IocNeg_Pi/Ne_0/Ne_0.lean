import Lemma.Complex.LogMul.eq.Add_Log.InAddArgS_IocNeg_Pi.Ne_0.Ne_0
open Complex


/--
attribute generated:
- [path](?lemma=Complex.PowMul.eq.Mul_Pow.InAddArgS_IocNeg_Pi.Ne_0.Ne_0)
- [comm](?lemma=Complex.Mul_Pow.eq.PowMul.InAddArgS_IocNeg_Pi.Ne_0.Ne_0)
-/
@[path, comm]
private lemma main
  {x y : ℂ}
-- given
  (h_x : x ≠ 0)
  (h_y : y ≠ 0)
  (h : x.arg + y.arg ∈ Ioc (-π) π)
  (w : ℂ) :
-- imply
  (x * y) ^ w = x ^ w * y ^ w := by
-- proof
  rw [cpow_def_of_ne_zero (mul_ne_zero h_x h_y), cpow_def_of_ne_zero h_x,
    cpow_def_of_ne_zero h_y]
  rw [LogMul.eq.Add_Log.InAddArgS_IocNeg_Pi.Ne_0.Ne_0 h_x h_y h]
  rw [add_mul, exp_add]


-- created on 2026-08-28
-- updated on 2026-12-17
