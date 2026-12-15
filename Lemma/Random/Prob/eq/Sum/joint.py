from util import *


def rewrite(Sum, self, *sym):
    conds = self.of(Pr)
    vars = []
    if conds.is_Conditioned:
        conds, given = conds.of(Conditioned)
    else:
        given = None

    limits = []
    for s in sym:
        conds &= s
        limits.append((s.bvar,))

    expr = Pr(conds, given=given)

    for limit in limits:
        if limit[0].is_integer:
            expr = Sum(expr, limit)
        else:
            expr = Integral(expr, limit)
    return expr

@apply
def apply(self, y):
    assert y.is_integer
    return Equal(self, rewrite(Sum, self, y))


@prove
def prove(Eq):
    from Lemma import Random, Bool

    x, y = Symbol(integer=True, random=True)
    Eq << apply(Pr(x), y)

    Eq << Bool.Cond.given.Imp.ImpNot.apply(Eq[0], cond=Equal(Pr(x), 0))

    Eq << Eq[-1].this.lhs.apply(Random.All_EqProb_Joint.SinglePSpacePi, y)

    Eq << Bool.FunctionEq.FunctionEq.apply(Eq[-1])

    Eq << Eq[-1].this.find(Sum).simplify()

    Eq << Eq[-1].this.find(Sum).apply(Random.Sum.eq.One.Conditioned)

    Eq << Bool.FunctionEq.FunctionEq.apply(Eq[1])

    Eq << Eq[-1].this.rhs.reversed

    Eq << Eq[-1].this.lhs.apply(Random.All_Imp_All_EqProbJoint__0, y)

    Eq << Bool.FunctionEq.FunctionEq.apply(Eq[-1])




if __name__ == '__main__':
    run()
# created on 2023-03-30
