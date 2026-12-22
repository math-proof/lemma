from util import *


@apply(given=True)
def apply(cond, exists):
    (fn, *limits_e), *limits_f = exists.of(All[Any])
    return All(Any(cond & fn, *limits_e), *limits_f)


@prove
def prove(Eq):
    from Lemma import Bool

    x, y = Symbol(real=True)
    A, B = Symbol(etype=dtype.real)
    f, g = Function(integer=True)
    Eq << apply(f(x, y) > 0, All[y:B](Any[x:A]((g(x, y) > 0))))

    Eq << Eq[-1].this.expr.apply(Bool.Any_And.Is.Cond.Any, index=0)

    Eq << Bool.All_And.All.All.given.apply(Eq[-1])

    Eq << Bool.Cond.of.All.apply(Eq[-1])


if __name__ == '__main__':
    run()

# created on 2019-03-13
