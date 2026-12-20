from util import *
from util.utility import given


@given
def apply(given):
    fn, *limits = given.of(All)
    return fn


@prove
def prove(Eq):
    from Lemma import Bool, Set

    S = Symbol(etype=dtype.real)
    e = Symbol(real=True)
    f = Function(shape=(), integer=True)
    Eq << apply(All[e:S](f(e) > 0))

    Eq << Set.All.All_Or_NotIn.apply(Eq[0])

    Eq << Bool.Or.Cond.apply(Eq[-1], index=0)




if __name__ == '__main__':
    run()

# created on 2018-12-13
# updated on 2023-05-20

from . import subst
