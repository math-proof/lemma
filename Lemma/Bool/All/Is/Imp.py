from util import *


@apply
def apply(given, *, simplify=True):
    fn1, *limits = given.of(All)
    cond = given.limits_cond
    if simplify:
        cond = cond.simplify()
    return Imply(cond, fn1)


@prove
def prove(Eq):
    from Lemma import Bool
    n = Symbol(integer=True, nonnegative=True)
    f, g = Symbol(integer=True, shape=(oo,))

    Eq << apply(All[n:Equal(f[n], g[n])](Equal(f[n + 1], g[n + 1])))

    Eq << Bool.Imp.et.Imp.Iff.apply(Eq[0])

    Eq << Eq[-2].this.lhs.apply(Bool.Function.All)

    Eq << Eq[-1].this.rhs.apply(Bool.Imp.All_Imp)


if __name__ == '__main__':
    run()
# created on 2018-12-22
