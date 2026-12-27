module
public import Instance.Ring.SweedlerH4
public import Instance.Module.Type.SweedlerH4
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- `SweedlerH4 k` is a `k`-algebra with scalar action factoring through multiplication by `e₀`. -/
noncomputable instance : Algebra k (SweedlerH4 k) :=
  Algebra.ofModule
    (fun r x y => by
      ext m; simp only [coeff_smul, coeff_mul]
      rw [Finset.mul_sum]; congr 1; ext i
      rw [Finset.mul_sum]; congr 1; ext j; ring)
    (fun r x y => by
      ext m; simp only [coeff_smul, coeff_mul]
      rw [Finset.mul_sum]; congr 1; ext i
      rw [Finset.mul_sum]; congr 1; ext j; ring)

end

end SweedlerH4
