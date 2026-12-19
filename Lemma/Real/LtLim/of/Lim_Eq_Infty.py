from util import *


@apply
def apply(eq_limit):
    tangent, (epsilon, S[-S.Infinitesimal]) = eq_limit.of(Equal[Limit, Infinity])
    delta = tangent * epsilon
    fx1, fx = delta.of(Expr - Expr)
    for x in fx.free_symbols:
        if fx1 == fx._subs(x, x + epsilon):
            break
    else:
        raise

    return Limit[epsilon:-S.Infinitesimal](fx1) < fx


@prove(proved=False)
def prove(Eq):
    from Lemma import Real, Set, Bool, Int, Nat

    x, epsilon = Symbol(real=True)
    f = Function(real=True)
    Eq << apply(Equal(Limit[epsilon:-S.Infinitesimal]((f(x + epsilon) - f(x)) / epsilon), oo))

    Eq << Real.All_Any_All_LtAbsSub.of.EqLim.apply(Eq[0], 'chi')

    Eq << Eq[-1].this.expr.apply(Bool.All.of.All.And.limits_cond)

    Eq << Eq[-1].this.find(Element).apply(Set.Lt.of.In_Icc)

    Eq << Eq[-1].this.expr.expr.apply(Int.LtMulS.of.Gt.Lt_0)

    Eq << Eq[-1].this.expr.expr.apply(Nat.Lt.transport, lhs=0)


if __name__ == '__main__':
    run()
# created on 2020-04-27
