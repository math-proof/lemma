from util import *


@apply(given=True)
def apply(given, index=None):
    function, *limits = given.of(Any)
    if index is None:
        cond = given.limits_cond
    else:
        from Lemma.Bool.Any_And_And.Any import limits_cond
        x, cond = limits_cond(limits, index)

    return Any((function & cond).simplify(), *limits)


@prove
def prove(Eq):
    from Lemma import Bool

    x, y = Symbol(real=True)
    f, g, h = Function(shape=(), integer=True)
    Eq << apply(Any[x:f(x) > 0, y:g(y) > 0](h(x, y) > 0))

    Eq << Bool.Any_And_And.Any.apply(Eq[0])

    Eq << Bool.Any_And_And.Any.exists_and_and_of_exists_exists.apply(Eq[1])


if __name__ == '__main__':
    run()
# created on 2019-02-19
