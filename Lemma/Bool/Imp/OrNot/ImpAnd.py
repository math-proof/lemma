from util import *
from util.utility import given


@given
def apply(given, *, cond=None):
    if cond.is_Inference:
        cond = cond.cond
    p, q = given.of(Imply)

    return Imply(p & cond, q), p.invert() | cond


@prove
def prove(Eq):
    from Lemma import Bool

    f, g = Function(integer=True)
    x, y = Symbol(integer=True)
    Eq << apply(Imply(Equal(f(x), f(y)), Equal(g(x), g(y))), cond=x > 0)

    Eq << Bool.Imp.ImpAnd_Not.ImpAnd.apply(Eq[0], cond=x > 0)

    Eq << Bool.Imp.Not.Contradiction.apply(Eq[-1])


if __name__ == '__main__':
    run()
# created on 2023-10-03
