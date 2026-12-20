from util import *
from util.utility import given


@given
def apply(given):
    p, q = given.of(Given)
    return p | q.invert()


@prove
def prove(Eq):
    from Lemma import Bool
    x, y = Symbol(integer=True)
    f, g = Function(integer=True)

    Eq << apply(Given(x > y, f(x) > g(y)))

    Eq << Eq[0].reversed

    Eq << Eq[-1].apply(Bool.OrNot)


if __name__ == '__main__':
    run()
# created on 2018-10-05
