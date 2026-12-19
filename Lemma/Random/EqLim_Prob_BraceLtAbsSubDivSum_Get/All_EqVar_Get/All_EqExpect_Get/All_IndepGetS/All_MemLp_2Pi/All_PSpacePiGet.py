from util import *


@apply(given=True)
def apply(eq_conditioned, eq_expect, eq_var, ε=None, n=None):
    ((x, k), S[x[:k].as_boolean()]), S[x[k]] = eq_conditioned.of(Equal[Conditioned[Indexed]])
    (S[x[k]], (S[x[k]],)), μ = eq_expect.of(Equal[Expectation])
    (S[x[k]], (S[x[k]],)), D = eq_var.of(Equal[Variance])
    σ = sqrt(D)
    assert ε > 0
    if n is None:
        n = k
    return Equal(Limit[n:oo](Pr(Abs(ReducedSum(x[:n]) / n - μ) < ε)), 1)


@prove
def prove(Eq):
    from Lemma import Random, Real, Nat, Vector

    x = Symbol(real=True, shape=(oo,), random=True)
    μ = Symbol(real=True)
    ε, σ = Symbol(positive=True)
    k = Symbol(integer=True)
    n = Symbol(integer=True, positive=True)
    *Eq[-3:], Eq.hypothesis = apply(Equal(x[k] | x[:k], x[k]), Equal(Expectation(x[k]), μ), Equal(Variance(x[k]), σ ** 2), ε, n)

    Eq << Random.VarianceFun_Sum.eq.Sum_Variance_Pi.All_MemLp_2Pi.PairwiseFun_Indep.apply(Eq[0], n=n)

    Eq << Eq[-1].this.find(Sum).expr.subs(Eq[2])

    # Eq << Eq.hypothesis.find(ReducedSum / Symbol)
    sample_mean = Eq.hypothesis.find(Mul[ReducedSum])
    Eq << Variance(sample_mean).this.apply(Random.Var.eq.Mul)

    Eq.eq_var = Eq[-1].subs(Eq[-2])

    Eq << Expectation(sample_mean).this.apply(Random.ExpectMul.eq.Mul_Expect)

    Eq << Eq[-1].this.rhs.find(ReducedSum).apply(Vector.Sum.eq.Sum_Get, k)

    Eq << Eq[-1].this.find(Expectation[Sum]).apply(Random.ExpectSum.eq.Sum_Expect)

    Eq << Eq[-1].subs(Eq[1])

    Eq << Random.RealPiBraceCond_Le_AbsSub.le.Div1Pow_2.Lt0.Lt0.Eq_Pow_2.EqGetPi.MemLp_2Pi.apply(Eq[-1], Eq.eq_var, sqrt(n) * ε / σ)

    Eq << Eq[-1].this.lhs.apply(Random.Prob.eq.Sub.SDiff)

    Eq << Nat.Le.of.Le.transport.apply(Eq[-1], lhs=0)

    Eq << -Eq[-1]

    Eq << Real.GeLim.of.Ge.apply(Eq[-1], (n, oo))

    Eq << Eq[-1].this.find(Limit[Mul]).apply(Real.Lim.eq.Mul)

    Eq << Eq[-1].this.rhs.find(Limit).doit()

    Eq << LessEqual(Eq[-1].find(Pr), 1, plausible=True)

    Eq << Real.LeLim.of.Le.apply(Eq[-1], (n, oo))

    Eq << Nat.Eq.of.Le.Le.apply(Eq[-3], Eq[-1])


if __name__ == '__main__':
    run()
# created on 2023-04-18
# updated on 2023-04-19
