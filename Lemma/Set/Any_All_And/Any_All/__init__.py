from util import *


@apply(given=True)
def apply(cond, exists):
    (fn, *limits_e), *limits_f = exists.of(Any[All])

    assert not cond.has(*(e for e, *_ in limits_e))
    assert not cond.has(*(e for e, *_ in limits_f))

    return Any(All(cond & fn, *limits_e), *limits_f)


@prove
def prove(Eq):
    from Lemma import Bool

    y, x = Symbol(real=True)
    B, A = Symbol(etype=dtype.real, given=True)
    g, h = Function(shape=(), integer=True)
    Eq << apply(h(A, B) > 0, Any[y:B](All[x:A]((g(x, y) > 0))))

    Eq << Eq[-1].this.expr.apply(Bool.All_And.All.All.given, simplify=None)

    Eq << Eq[-1].this.find(Or).apply(Bool.Or.Cond, 1, simplify=None)

    Eq << ~Eq[-1]

    Eq << Bool.All_And.of.All.Cond.apply(Eq[0], Eq[-1], simplify=None)

    Eq << Bool.All.All_And.apply(Eq[-1], 1)

    Eq << ~Eq[-1]


if __name__ == '__main__':
    run()
# created on 2019-03-14
from . import Any_All
from . import In
