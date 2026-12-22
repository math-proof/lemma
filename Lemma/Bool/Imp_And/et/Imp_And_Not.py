from util import *


@apply(given=True, simplify=False)
def apply(given, *, cond=None):
    assert cond.is_bool
    return Imply(cond, given & cond), Imply(cond.invert(), given & cond.invert())


@prove
def prove(Eq):
    from Lemma import Bool

    e = Symbol(integer=True)
    f = Function(integer=True)
    Eq << apply(f(e) > 0, cond=e > 0)

    Eq << Bool.Imp.et.ImpNot.apply(Eq[0], cond=e > 0)

    Eq << Bool.Imp_And.ImpAnd.apply(Eq[-2])
    Eq << Bool.Imp_And.ImpAnd.apply(Eq[-1])


if __name__ == '__main__':
    run()
# created on 2019-03-18
