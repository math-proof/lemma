from util import *


@apply(given=True)
def apply(dist):
    x = dist.of(Distributed[NormalDistribution[Zero, One]])
    return Distributed(x ** 2, ChiSquaredDistribution(1))


@prove
def prove(Eq):
    from Lemma import Random, Real, Set

    x = Symbol(real=True, random=True)
    n = Symbol(integer=True, positive=True)
    Eq << apply(Distributed(x, NormalDistribution(0, 1)))

    Eq << Random.MEqProb.HasLaw_WithDensityMeasure.Measurable.apply(Eq[0])

    y = Symbol(real=True, nonnegative=True)
    Eq << Random.HasLaw_WithDensityMeasure.MEqProb.Measurable.apply(Eq[1], y)

    Eq << Eq[-1].lhs.this.apply(Random.Prob.eq.Grad)

    Eq << Eq[-1].this.find(Integral).apply(Real.Integral.eq.Add.split, 0)

    Eq << Eq[-1].subs(Eq[2])

    Eq << Eq[-1].this.find(Integral[2]).apply(Real.Integral.eq.Integral_Mul.of.Gt_0, x.bvar, -x.bvar)

    Eq << Eq[-1].this.find(Mul[~Integral]).apply(Real.Integral.eq.Neg)

    Eq << Eq[-1].this.find(Integral).simplify()

    Eq << Eq[-1].this.find(LessEqual).apply(Set.LeSquare.Is.In.Icc)

    Eq << Eq[-1].this.find(Integral).apply(Real.Integral.limits.absorb)

    Eq << Eq[-1].this.find(Derivative).apply(Real.Grad.Integral.eq.Mul.Grad)

    Eq << Eq[-1].this.find(Derivative).doit()
    # https://www.asmeurer.com/blog/




if __name__ == '__main__':
    run()
# created on 2021-07-18
# updated on 2023-06-18
