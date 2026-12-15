from util import *
from util.utility import given


@given
def apply(cond, any):
    fn, *limits = any.of(Any)

    assert not cond.has(*any.variables)
    return Any(fn & cond, *limits)


@prove
def prove(Eq):
    from Lemma import Bool

    x, y = Symbol(integer=True)
    A = Symbol(etype=dtype.integer)
    f, g = Function(integer=True)
    Eq << apply(f(y) > 0, Any[x:A](g(x) > 0))

    Eq << Bool.Any.et.Any.Any_And.apply(Eq[-1])
    Eq << Bool.And_And.of.And.apply(Eq[-1])


if __name__ == '__main__':
    run()
# created on 2018-08-24
