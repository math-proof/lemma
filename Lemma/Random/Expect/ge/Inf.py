from util import *


def extract(self):
    expr, *limits = self.of(Expectation)
    if expr.is_Conditioned:
        expr, given = expr.args
    else:
        given = None
    vars = []
    for x, *ab in self.limits:
        if not expr._has(x):
            continue

        assert not ab
        vars.append((x.bvar,))
        expr = expr._subs(x, x.bvar)
    return expr, *vars

@apply
def apply(self):
    return GreaterEqual(self, Inf(*extract(self)), evaluate=False)


@prove
def prove(Eq):
    from Lemma import Random, Real, Nat

    D = Symbol(integer=True, positive=True)
    θ = Symbol(real=True, shape=(D,))
    x, y = Symbol(random=True, real=True)
    f = Function(real=True)
    Eq << apply(Expectation[θ](f(x) | y))

    Eq << Eq[-1].this.lhs.apply(Random.All_Eq_Integral_SMulProb_Cond.Measurable.SinglePSpacePi)

    Eq << Real.All_Ge_Inf.apply(Eq[1].rhs)

    Eq << Random.Prob.ge.Zero.apply(Eq[-2].find(Pr))

    Eq << Nat.GeMul.of.Ge_0.Ge.apply(Eq[-1], Eq[-2])

    Eq << Real.GeIntegral.of.Ge.apply(Eq[-1], [x.bvar])

    Eq << Eq[-1].this.find(Integral[Pr]).apply(Random.All_Eq1Integral_ProbCond)





if __name__ == '__main__':
    run()
# created on 2023-04-04
# updated on 2023-04-22
