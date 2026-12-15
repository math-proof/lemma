from util import *


@apply
def apply(self):
    expr, *limits = self.of(Re[Sum])
    return Equal(self, Sum(Re(expr), *limits))


@prove
def prove(Eq):
    from Lemma import Finset, Nat

    x = Symbol(real=True)
    f = Function(complex=True)
    k = Symbol(integer=True)
    n = Symbol(integer=True, nonnegative=True, given=False)
    Eq << apply(Re(Sum[k:n](f[k](x))))

    Eq << Eq[0].subs(n, n + 1)

    Eq << Eq[-1].this.find(Sum).apply(Finset.SumIco.eq.AddSumIco.of.Le)

    Eq << Eq[-1].this.lhs.find(Sum).apply(Finset.SumIco.eq.AddSumIco.of.Le)

    Eq << Imply(Eq[0], Eq[1], plausible=True)

    Eq << Nat.Eq_IteEq_0.All_ImpEqS.apply(Eq[-1], n)




if __name__ == '__main__':
    run()
# created on 2023-10-02
