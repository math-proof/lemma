from util import *
from util.utility import given


@given
def apply(imply):
    from Lemma.Set.Or_NotIn.All import rewrite_as_Or
    return rewrite_as_Or(imply)


@prove
def prove(Eq):
    from Lemma import Bool
    x = Symbol(integer=True)
    f = Function(shape=(), integer=True)
    A = Symbol(etype=dtype.integer, given=True)

    Eq << apply(All[x:A](f(x) > 0))

    Eq << ~Eq[0]

    Eq << Bool.Any_And.Any.main.apply(Eq[-1], simplify=None)

    Eq << Eq[-1].this.expr.apply(Bool.EqToNat_1, split=False)

    Eq << Bool.EqToNatNot_0.apply(Eq[1])

    Eq << Eq[-2].this.expr.apply(Bool.Eq.Eq.Eq, Eq[-1])


if __name__ == '__main__':
    run()

# created on 2018-02-17
from . import main
