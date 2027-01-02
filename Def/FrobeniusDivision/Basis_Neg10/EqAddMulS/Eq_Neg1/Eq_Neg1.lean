module
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section


namespace FrobeniusDivision

noncomputable def quatBasis {A : Type*} [DivisionRing A] [Algebra ℝ A]
    {i j : A} (hi : i * i = -1) (hj : j * j = -1)
    (hanti : i * j + j * i = 0) :
    QuaternionAlgebra.Basis (R := ℝ) A (-1) 0 (-1) := by
  refine QuaternionAlgebra.Basis.mk i j (i * j) ?_ ?_ rfl ?_
  · rw [hi, neg_smul, one_smul, zero_smul, add_zero]
  · rw [hj, neg_smul, one_smul]
  · rw [zero_smul, zero_sub]
    exact eq_neg_of_add_eq_zero_right hanti

end FrobeniusDivision
