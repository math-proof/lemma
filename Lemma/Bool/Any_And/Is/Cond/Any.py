from util import *
from util.utility import given


@given
def apply(imply, index=-1):
    [*eqs], *limits = imply.of(Any[And])
    cond = eqs[index]
    del eqs[index]

    return cond, Any(And(*eqs), *limits)


@prove
def prove(Eq):
    from Lemma import Bool

    x = Symbol(real=True)
    A = Symbol(etype=dtype.real)
    f, g = Function(integer=True)
    Eq << apply(Any[x:A]((g(x) > 0) & (f(x) > 0)))

    Eq << Bool.Any_And.Any.All.apply(Eq[1], Eq[2])


if __name__ == '__main__':
    run()

# created on 2018-12-03


