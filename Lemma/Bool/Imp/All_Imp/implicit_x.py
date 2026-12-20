from util import *
from util.utility import given


@given
def apply(given, wrt=None):
    cond, q = given.of(Imply)
    if wrt is None:
        wrt = cond.wrt
    return All[wrt:cond](q)


@prove
def prove(Eq):
    from Lemma import Bool, Set
    x, y = Symbol(integer=True)
    f, g = Function(integer=True)

    Eq << apply(Imply(x > y, f(x) > g(y)))

    Eq << Bool.OrNot.apply(Eq[0])

    Eq << Eq[-1].apply(Set.Or_NotIn.All.main, pivot=1)


if __name__ == '__main__':
    run()
# created on 2019-10-04
