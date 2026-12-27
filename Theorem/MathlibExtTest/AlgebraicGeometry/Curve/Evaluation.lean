/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/AlgebraicGeometry/Curve/Evaluation.lean -/
module

public import Def.AlgebraicGeometry.Curve.Evaluation
public import Lemma.MvPolynomial.Eval.eq.Prod_Pow
public import Lemma.MvPolynomial.Eval0.eq.One
public import Lemma.MvPolynomial.Eval_Single.eq.Pow
public import Lemma.MvPolynomial.EvalAdd.eq.MulEvalS
public import Lemma.MvPolynomial.Eval.eq.PowEval
open Finsupp

public section

namespace CurveDivisor

variable {C G : Type*} [CommGroup G]

example (f : C → G) (D : CurveDivisor C) :
    eval f D = D.prod (fun P n ↦ f P ^ n) :=
  MvPolynomial.Eval.eq.Prod_Pow

example (f : C → G) : eval f (0 : CurveDivisor C) = 1 := by
  simp

example (f : C → G) (P : C) (n : ℤ) :
    eval f (Finsupp.single P n) = f P ^ n :=
  MvPolynomial.Eval_Single.eq.Pow

example (f : C → G) (D₁ D₂ : CurveDivisor C) :
    eval f (D₁ + D₂) = eval f D₁ * eval f D₂ :=
  MvPolynomial.EvalAdd.eq.MulEvalS

example (f : C → G) (n : ℤ) (D : CurveDivisor C) :
    eval f (n • D) = eval f D ^ n :=
  MvPolynomial.Eval.eq.PowEval

example (f : C → G) (P : C) :
    eval f (Finsupp.single P (2 : ℤ)) = f P ^ (2 : ℤ) :=
  MvPolynomial.Eval_Single.eq.Pow

example (f : C → G) (P : C) :
    eval f (Finsupp.single P (-1 : ℤ)) = (f P)⁻¹ := by
  rw [MvPolynomial.Eval_Single.eq.Pow, zpow_neg_one]

end CurveDivisor
