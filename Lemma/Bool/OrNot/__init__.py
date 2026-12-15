from util import *
from util.utility import given



@given
def apply(given):
    p, q = given.of(Imply)
    return p.invert() | q


@prove
def prove(Eq):
    from Lemma import Bool
    x, y = Symbol(integer=True)
    f, g = Function(integer=True)

    Eq << apply(Imply(x > y, f(x) > g(y)))

    Eq << Eq[0].this.apply(Bool.Imp.Is.Or_Not)


if __name__ == '__main__':
    run()
# created on 2018-01-31
del given
from . import given
from . import ImpNot
