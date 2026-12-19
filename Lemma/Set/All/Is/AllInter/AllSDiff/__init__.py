from util import *


@apply
def apply(self, *, cond=None, wrt=None, evaluate=False):
    from Lemma.Finset.Sum.eq.AddSumS import split
    return split(All, self, cond, wrt=wrt)


@prove
def prove(Eq):
    from Lemma import Bool

    x = Symbol(integer=True)
    f = Function(real=True)
    A, B = Symbol(etype=dtype.integer)
    Eq << apply(All[x:A](f(x) > 0), cond=B)

    Eq << Bool.Imp.et.Imp.Iff.apply(Eq[0])

    Eq << Eq[-2].this.rhs.apply(Bool.AllOr.of.All.All.given)

    Eq << Eq[-1].this.lhs.apply(Bool.AllOr.of.All.All)


if __name__ == '__main__':
    run()

# created on 2018-04-23
from . import split
