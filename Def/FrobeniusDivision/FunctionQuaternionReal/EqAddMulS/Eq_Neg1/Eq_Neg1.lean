module
public import Def.FrobeniusDivision.Basis_Neg10.EqAddMulS.Eq_Neg1.Eq_Neg1
@[expose] public section


namespace FrobeniusDivision

noncomputable def quatHom {A : Type*} [DivisionRing A] [Algebra ℝ A]
    {i j : A} (hi : i * i = -1) (hj : j * j = -1)
    (hanti : i * j + j * i = 0) : Quaternion ℝ →ₐ[ℝ] A :=
  (quatBasis hi hj hanti).liftHom

end FrobeniusDivision
