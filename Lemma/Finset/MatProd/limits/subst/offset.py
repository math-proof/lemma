from util import *


@apply
def apply(self, index=0, offset=None):
    from Lemma.Finset.SumIco.eq.Sum_UFnAdd import limits_subs
    return Equal(self, limits_subs(MatProd, self, index, offset), evaluate=False)


@prove
def prove(Eq):
    from Lemma import Tensor, Nat

    n, d = Symbol(integer=True)
    k = Symbol(integer=True, positive=True)
    f = Function(real=True, shape=(k, k))
    m = Symbol(integer=True, nonnegative=True, given=False)
    Eq << apply(MatProd[n:m](f(n)), d)

    Eq << Eq[0].subs(m, 0)

    Eq.induct = Eq[0].subs(m, m + 1)

    Eq << Eq.induct.this.lhs.apply(Tensor.MatProd.eq.DotMatProd)

    Eq << Eq[-1].this.rhs.apply(Tensor.MatProd.eq.DotMatProd)

    Eq << Eq[0] @ f(m)

    Eq << Imply(Eq[0], Eq.induct, plausible=True)

    Eq << Nat.Function.All_Function.apply(Eq[-1], n=m, start=0)


if __name__ == '__main__':
    run()
# created on 2020-08-30
