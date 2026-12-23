from util import *


@apply(given=True)
def apply(given, wrt=None):
    cond, q = given.of(Imply)
    if wrt is None:
        wrt = cond.wrt
    return All[wrt:cond](q)


@prove
def prove(Eq):
    from Lemma import Bool
    x, y = Symbol(integer=True)
    f, g = Function(integer=True)
    Eq << apply(Imply(x > y, f(x) > g(y)))

    Eq << Bool.OrNot.ImpNot.apply(Eq[0])

    Eq << Eq[-1].apply(Bool.All.All_OrNot, pivot=1)


if __name__ == '__main__':
    run()
# created on 2019-09-01
from . import Imp_Any
