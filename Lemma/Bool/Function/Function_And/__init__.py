from util import *
from functools import partial
from util.utility import given


@partial(given, simplify=False)
def apply(given):
    cond, fy = given.of(Imply)
    return Imply(cond, cond & fy)


@prove
def prove(Eq):
    from Lemma import Bool

    a, b, c = Symbol(integer=True)
    n = Symbol(integer=True, nonnegative=True)
    f, g = Symbol(integer=True, shape=(oo,))
    Eq << apply(Imply(Equal(a, 0), Equal(c, 0)))

    Eq << Bool.Function.Function_And.left.apply(Eq[1], index=1)


if __name__ == '__main__':
    run()
# created on 2018-06-10
from . import left
