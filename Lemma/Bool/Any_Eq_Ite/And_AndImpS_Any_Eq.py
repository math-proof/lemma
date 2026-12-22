from util import *
from util.utility import given


@given
def apply(self):
    cond, *limits = self.of(Any)
    from Lemma.Bool.Cond_Ite.Is.And.Imp import piecewise_to_et
    args = piecewise_to_et(cond)
    infers = []
    for eq in args:
        p, q = eq.of(Imply)
        q = Any(q, *limits).simplify()
        infers.append(Imply(p, q))

    return tuple(infers)


@prove
def prove(Eq):
    from Lemma import Bool

    n = Symbol(integer=True, positive=True)
    x = Symbol(real=True, shape=(n, n))
    i, j = Symbol(integer=True)
    p, q, r = Function(real=True, shape=())
    Eq << apply(Any[x](Equal(x[i, j], Piecewise((p(x), j < i), (q(x), j > i), (r(x), True)))))

    Eq << Eq[0].this.expr.apply(Bool.BFn_Ite.given.Imp.Imp)

    Eq << Bool.Any_AndImpS.AndImpS_Any.apply(Eq[-1])


if __name__ == '__main__':
    run()
# created on 2023-07-01
