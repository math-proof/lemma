module
public import Theorem.v1.Atlas.NumberTheoryI.code.DirichletSeries
@[expose] public section


namespace ArakelovDivisor

section

variable {K : Type*} [Field K] {hG : IsGlobalField K}

noncomputable instance : CommGroup (ArakelovDivisor K hG) where
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc a b c := by ext v; simp [mul_assoc]
  one_mul a := by ext v; simp
  mul_one a := by ext v; simp
  mul_comm a b := by ext v; simp [mul_comm]
  inv_mul_cancel a := by
    ext v
    show (a.val v)⁻¹ * a.val v = 1
    exact inv_mul_cancel₀ (ne_of_gt (a.pos v))

end

end ArakelovDivisor
