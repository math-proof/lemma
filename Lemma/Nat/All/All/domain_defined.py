from util import *
from util.utility import given


@given
def apply(given, wrt=None):
    expr, *limits = given.of(All)

    if wrt is None:
        i = 0
    else:
        i = given.variables.index(wrt)

    limit = limits[i]

    if len(limit) == 1:
        x = limit[0]
        S = x.universalSet
    else:
        x, S = limit.coerce_setlimit()

    domain = expr.domain_defined(x)
    limit = (x, domain & S)
    limits[i] = limit
    return All(expr, *limits)


@prove
def prove(Eq):
    from Lemma import Set, Bool

    m, n = Symbol(integer=True, positive=True, given=True)
    f = Symbol(real=True, shape=(n,), given=True)
    i = Symbol(integer=True)
    Eq << apply(All[i:Range(m)](f[i] > 0))

    Eq << Set.Or_NotIn.All.apply(Eq[1])

    Eq << ~Eq[0]

    Eq << Bool.Any_And.Any.All.apply(Eq[-2], Eq[-1])

    Eq << Bool.Any_And_And.Any.apply(Eq[-1], simplify=None)

    Eq << Eq[-1].this.find(Range).apply(Set.Ico.Min.eq.union, simplify=None)

    Eq << Eq[-1].this(i).find(Element).simplify()


if __name__ == '__main__':
    run()
# created on 2022-01-08
