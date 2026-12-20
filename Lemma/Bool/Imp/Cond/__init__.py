from util import *


@apply(given=True)
def apply(given, *, cond=None):
    assert cond.is_bool
    return Imply(cond, given)


@prove
def prove(Eq):
    from Lemma import Bool

    e = Symbol(integer=True)
    f = Function(integer=True, shape=())
    Eq << apply(f(e) > 0, cond=e > 0)

    Eq << Eq[-1].apply(Bool.OrNot)

    Eq << Bool.Or.Cond.apply(Eq[-1], index=0)




if __name__ == '__main__':
    run()


# created on 2018-02-06
# updated on 2023-05-20


from . import unbounded
from . import main
