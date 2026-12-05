module
public import Def.NumberTheory.ImaginaryQuadraticDiscriminant.Part2
public import Lemma.Nat.ImaginaryQuadraticDiscriminant
public import Mathlib.Tactic.NormNum
public import Def.MathlibExtTest.NumberTheory.ImaginaryQuadraticDiscriminant
set_option autoImplicit false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/ImaginaryQuadraticDiscriminant.lean -/
/-! Tests for the canonical imaginary quadratic discriminant API. -/
namespace ImaginaryQuadraticDiscriminant

/-- Projection: `u = 2`. -/
example : decomp_neg_twelve.u = (2 : Int) := rfl

/-- Projection: `D_K = -3`. -/
example : decomp_neg_twelve.D_K = (-3 : Int) := rfl

/-- The packaged equation projects back to `-12 = u ^ 2 * D_K`. -/
example : (-12 : Int) = decomp_neg_twelve.u ^ 2 * decomp_neg_twelve.D_K :=
  _root_.Nat.ImaginaryQuadraticDiscriminant.prop_eq decomp_neg_twelve

/-- The conductor remains normalized by `u ≥ 1`. -/
example : decomp_neg_twelve.u ≥ 1 :=
  _root_.Nat.ImaginaryQuadraticDiscriminant.u_ge_one decomp_neg_twelve

/-- The fundamental factor remains fundamental in the canonical sense. -/
example : MetaMathlibExt.IsFundamentalDiscriminant decomp_neg_twelve.D_K :=
  _root_.Nat.ImaginaryQuadraticDiscriminant.isFundamentalImaginaryQuadraticDiscriminant_isFundamentalDiscriminant
    (_root_.Nat.ImaginaryQuadraticDiscriminant.isFundamental decomp_neg_twelve)

/-- Consequently, `-12` is not fundamental imaginary. -/
example : ¬ IsFundamentalImaginaryQuadraticDiscriminant (-12 : Int) := by
  rintro ⟨_, hcan⟩
  exact not_fund_neg_twelve_canonical hcan

end ImaginaryQuadraticDiscriminant
