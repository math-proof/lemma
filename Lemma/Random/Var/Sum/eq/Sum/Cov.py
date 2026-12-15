from util import *


@apply
def apply(self, j=None):
    (xi, (i, S[0], n)), *limits_v = self.of(Variance[Sum])
    assert not self.is_random
    assert i != j
    if j is None:
        j = self.generate_var(integer=True, excludes=i)
    xj = xi._subs(i, j)
    assert not xj._has(i)
    return Equal(self, Sum[j:n, i:n](Covariance(xi, xj)))


@prove
def prove(Eq):
    from Lemma import Random, Finset, Nat

    x = Symbol(real=True, shape=(oo,), random=True)
    i, j = Symbol(integer=True)
    n = Symbol(integer=True, nonnegative=True, given=False)
    Eq << apply(Variance(Sum[i:n](x[i])), j)

    Eq.induct = Eq[0].subs(n, n + 1)

    Eq << Eq.induct.this.find(Sum).apply(Finset.SumIco.eq.AddSumIco.of.Le)

    Eq << Eq[-1].this.lhs.find(Sum).apply(Finset.SumIco.eq.AddSumIco.of.Le)

    Eq << Eq[-1].this.lhs.apply(Random.Var.Add.eq.Add.Cov)

    Eq << Eq[-1].this.find(Covariance).apply(Random.Cov.Sum.eq.Sum.Cov)

    Eq << Eq[-1].this.rhs.find(Sum).apply(Finset.SumIco.eq.AddSumIco.of.Le)

    Eq << Eq[-1].this.lhs.find(Sum[Covariance]).limits_subs(i, j)

    Eq << Eq[-1].this.find(Variance).apply(Random.Var.eq.Cov)

    Eq << Eq[-1].this.rhs.apply(Finset.Sum.limits.separate)

    Eq << Eq[-1].this.find(Sum[~Sum]).apply(Finset.SumIco.eq.AddSumIco.of.Le)

    Eq << Eq[-1].this.rhs.apply(Finset.Sum_Add.eq.AddSumS)

    Eq << Eq[-1].this.find(Covariance).apply(Random.Cov.Sum.eq.Sum.Cov)

    Eq << Imply(Eq[0], Eq.induct, plausible=True)

    Eq << Nat.Function.All_Function.apply(Eq[-1], n, 0)




if __name__ == '__main__':
    run()
# created on 2023-04-19

