from util import *


@apply
def apply(gt_zero, dist, b=0):
    a = gt_zero.of(Expr > 0)
    x, (mu, sigma) = dist.of(Distributed[Symbol, NormalDistribution])
    return Distributed(a * x + b, NormalDistribution(a * mu + b, a ** 2 * sigma))


@prove
def prove(Eq):
    from Lemma import Real, Random, Bool, Nat, Complex, Int, Rat

    x = Symbol(real=True, random=True)
    mu, b = Symbol(real=True)
    sigma = Symbol(positive=True)
    a = Symbol(real=True)
    Eq << apply(a > 0, Distributed(x, NormalDistribution(mu, sigma ** 2)), b)

    y = Symbol(real=True)
    Eq << Random.HasLaw_WithDensityMeasure.MEqProb.Measurable.apply(Eq[-1], y)

    Eq << Int.EqAbs.of.Gt_0.apply(Eq[0])

    Eq << Eq[-2].subs(Eq[-1])

    Eq.eq_prob, *Eq[-2:] = Bool.And_And.given.And.Cond.apply(Eq[-1], None)

    Eq << Nat.Ne.of.Gt.apply(Eq[0])

    Eq << Complex.NeNorm_0.Ne_0.apply(Eq[-2])

    Eq << Eq.eq_prob.lhs.this.apply(Random.Prob.eq.Grad)

    Eq << Random.MEqProb.HasLaw_WithDensityMeasure.Measurable.apply(Eq[1])

    Eq << Eq[-2].subs(Eq[-1])

    Eq << Eq[-1].this.find(Integral).apply(Real.Integral.eq.Mul)

    Eq << Real.LtAddMul.Is.Lt_DivNeg.Gt_0.apply(Eq[0], cond=Eq[-1].find(LessEqual))

    Eq << Eq[-2].subs(Eq[-1])

    Eq << Eq[-1].this.find(Integral).apply(Real.Integral.doit.Bool)

    Eq << Eq[-1].this.find(Derivative).apply(Real.Grad.Integral.eq.Mul.Grad)

    Eq << Eq[-1].this.find(Derivative).doit()

    Eq << Eq[-1].this.find(Exp[~Mul]).find(Add).apply(Rat.SubDivS1.eq.DivSub.of.Ne_0.Ne_0)





if __name__ == '__main__':
    run()
# created on 2023-04-10
# updated on 2025-04-20
