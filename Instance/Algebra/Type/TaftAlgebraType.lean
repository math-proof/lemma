module
public import Instance.Ring.TaftAlgebraType
public import Instance.Module.Type.TaftAlgebraType
@[expose] public section


namespace TaftAlgebraType

section

variable {k : Type*} [Field k] {n : ℕ} [NeZero n] {q : k}
variable [Fact (q ^ n = 1)]

/-- `k`-algebra structure on the Taft algebra, derived from the module and ring structures via
`Algebra.ofModule`. -/
noncomputable instance : Algebra k (TaftAlgebraType n q k) :=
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

end TaftAlgebraType
