from util import *


@apply(given=True)
def apply(given, wrt=None):
    or_eqs = given.of(Or)
    assert len(or_eqs) == 2
    from Lemma.Bool.BFnIte.of.OrAndS import expr_cond_pair
    return LessEqual(Piecewise(*expr_cond_pair(LessEqual, or_eqs, wrt, reverse=True)).simplify(), wrt)


@prove
def prove(Eq):
    from Lemma import Bool

    x, p = Symbol(real=True, given=True)
    A = Symbol(etype=dtype.real, given=True)
    f, g = Function(real=True)
    Eq << apply(LessEqual(f(x), p) & Element(x, A) | LessEqual(g(x), p) & NotElement(x, A), wrt=p)

    Eq << Eq[1].apply(Bool.Cond.given.Or.OrNot, cond=Element(x, A))

    Eq << Bool.And_And.given.And.Cond.apply(Eq[-1])

    Eq <<= ~Eq[-2], ~Eq[-1]

    Eq <<= Eq[-2].this.apply(Bool.BFn.of.BFnIte.Cond, invert=True, swap=True, ret=1), Eq[-1].this.apply(Bool.BFn.of.BFnIte.Cond, swap=True, ret=1)

    Eq <<= Eq[-2] & Eq[0], Eq[-1] & Eq[0]

    Eq << Bool.And.ou.And.AndOr.apply(Eq[-1])

    Eq << Bool.And.ou.And.AndOr.apply(Eq[-2])


if __name__ == '__main__':
    run()

# created on 2018-06-25
5
