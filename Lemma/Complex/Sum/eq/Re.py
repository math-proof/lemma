from util import *


@apply
def apply(self, *, simplify=True):
    arg, *limits = self.of(Sum[Re])
    sum = Sum(arg, *limits)
    if simplify:
        sum = sum.simplify()
    return Equal(self, Re(sum))


@prove
def prove(Eq):
    from Lemma import Finset, Nat

    n = Symbol(integer=True, nonnegative=True, given=False)
    z = Symbol(complex=True, shape=(oo,))
    k = Symbol(integer=True)
    Eq << apply(Sum[k:n](Re(z[k])))

    Eq << Eq[0].subs(n, n + 1)

    Eq << Eq[-1].this.lhs.apply(Finset.SumIco.eq.AddSumIco.of.Le)

    Eq << Eq[-1].this.rhs.arg.apply(Finset.SumIco.eq.AddSumIco.of.Le)

    Eq << Imply(Eq[0], Eq[1], plausible=True)

    Eq << Nat.Function.All_Function.apply(Eq[-1], n, 0)





if __name__ == '__main__':
    run()
# created on 2023-06-03
# updated on 2023-06-27
