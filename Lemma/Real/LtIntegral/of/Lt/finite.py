from util import *


@apply
def apply(given, *limits):
    lhs, rhs = given.of(Less)

    return Less(Integral(lhs, *limits).simplify(), Integral(rhs, *limits).simplify())


@prove
def prove(Eq):
    from Lemma import Real, Set
    x, a, b = Symbol(real=True)

    f, g = Function(shape=(), real=True)

    Eq << apply(Less(f(x), g(x)), (x, a, b))

    Eq << Eq[0].apply(Set.All.All, (x, a, b))

    Eq << Real.LtIntegral.of.All_Lt.apply(Eq[-1])


if __name__ == '__main__':
    run()

# created on 2019-12-31
