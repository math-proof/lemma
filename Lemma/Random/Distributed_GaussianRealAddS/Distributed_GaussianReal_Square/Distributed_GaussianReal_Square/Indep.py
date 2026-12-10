from util import *


@apply(given=True)
def apply(eq_conditioned, dist0, dist1):
    x0, (mu0, sigma0) = dist0.of(Distributed[Symbol, NormalDistribution])
    x1, (mu1, sigma1) = dist1.of(Distributed[Symbol, NormalDistribution])
    (S[x1], S[x0.as_boolean()]), S[x1] = eq_conditioned.of(Equal[Conditioned])
    return Distributed(x0 + x1, NormalDistribution(mu0 + mu1, sigma0 + sigma1))


@prove
def prove(Eq):
    from Lemma import Random, Real, Rat

    x0, x1 = Symbol(real=True, random=True)
    mu0, mu1 = Symbol(real=True)
    sigma0, sigma1 = Symbol(positive=True)
    Eq << apply(Equal(x1 | x0, x1), Distributed(x0, NormalDistribution(mu0, sigma0 ** 2)), Distributed(x1, NormalDistribution(mu1, sigma1 ** 2)))

    y = Symbol(real=True)
    Eq << Random.HasLaw_WithDensityMeasure.MEqProb.Measurable.apply(Eq[-1], y)

    Eq << Eq[-1].lhs.this.apply(Random.Prob.eq.Grad)

    Eq << Random.Eq_Mul.EqGetPiCondPreimageS.MeasurableSet.Measurable.apply(Eq[0])

    Eq << Eq[-2].subs(Eq[-1])

    Eq << Eq[-1].this.find(Integral).apply(Real.Integral.limits.separate)


    Eq << Random.MEqProb.HasLaw_WithDensityMeasure.Measurable.apply(Eq[1])
    Eq << Random.MEqProb.HasLaw_WithDensityMeasure.Measurable.apply(Eq[2])

    Eq << Eq[-3].subs(Eq[-2], Eq[-1])

    Eq << Eq[-1].this.find(Exp * ~Integral).apply(Real.Integral.eq.Mul)

    Eq << Eq[-1].this.find(Integral, Integral).apply(Real.Integral.doit.Bool)

    Eq << Eq[-1].this.find(Derivative).apply(Real.Grad.eq.Integral)

    Eq << Eq[-1].this.find(Derivative).apply(Real.Grad.Integral.eq.Mul.Grad)

    Eq << Eq[-1].this.find(Derivative).doit()

    Eq << Eq[-1].this.find(Exp * Exp).apply(Real.MulExpS.eq.ExpAdd)

    Eq << Eq[-1].this.find(Integral).apply(Real.Integral.Exp.eq.Mul.quadratic)

    Eq << Eq[-1].this.find(Exp[Mul[~Add]]).apply(Rat.Add.eq.Add.square_completing, y)





if __name__ == '__main__':
    run()

# created on 2021-07-25
# updated on 2023-04-30
