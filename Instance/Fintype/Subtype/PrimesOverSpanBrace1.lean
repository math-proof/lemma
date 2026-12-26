module
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.NumberField.Basic
@[expose] public section


namespace NumberField.Ideal

section

variable (K : Type*) [Field K] [NumberField K]

/-- Per-fiber `Fintype`: a nonzero prime of `ℤ` is maximal, so each
`primesOver` set is finite. -/
noncomputable instance fiberFintype (M : ℕ)
    (p : {p : ℕ // p.Prime ∧ p ≤ M}) :
    Fintype ↥((Ideal.span ({(p.1 : ℤ)} : Set ℤ)).primesOver (𝓞 K)) := by
  have hcast : ((p.1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast p.2.1.ne_zero
  have hprime : (Ideal.span ({(p.1 : ℤ)} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime hcast).mpr (Nat.prime_iff_prime_int.mp p.2.1)
  have hP0 : Ideal.span ({(p.1 : ℤ)} : Set ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hcast
  have hmax : (Ideal.span ({(p.1 : ℤ)} : Set ℤ)).IsMaximal :=
    hprime.isMaximal hP0
  infer_instance

end

end NumberField.Ideal
