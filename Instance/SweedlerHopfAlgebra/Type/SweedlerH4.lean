module
public import Theorem.v1.Atlas.TensorCategories.code.SweedlerHopfInstance.Part8
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- `SweedlerH4 k` is an instance of the abstract `SweedlerHopfAlgebra` axiomatisation,
witnessing that the concrete model satisfies the textbook Sweedler defining relations. -/
noncomputable instance sweedlerHopfAlgebra [CharZero k] :
    SweedlerHopfAlgebra k (SweedlerH4 k) where
  g := gen_g
  x := gen_x
  g_sq := by
    change (e 1 : SweedlerH4 k) * e 1 = 1
    rw [e1_mul_e1, e_zero_eq_one]
  x_sq := by
    change (e 2 : SweedlerH4 k) * e 2 = 0
    ext m
    simp only [coeff_mul, coeff_e, coeff_zero', Fin4_sum, basisMul]
    fin_cases m <;> simp
  gx_comm := gen_gx_comm
  char_ne_two := two_ne_zero
  comul_g := comul_gen_g
  comul_x := comul_gen_x
  counit_g := counit_gen_g
  counit_x := counit_gen_x
  antipode_g := antipode_gen_g
  antipode_x := by rw [antipode_gen_x, gen_gx_comm]
  finrank_eq := finrank_eq

end

end SweedlerH4
