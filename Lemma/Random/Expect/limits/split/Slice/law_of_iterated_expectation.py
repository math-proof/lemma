from util import *


@apply
def apply(self, *indices):
    if len(indices) == 1:
        i = 0
        j, = indices
    else:
        i, j = indices

    expr, *limits = self.of(Expectation)
    x, = limits[i]

    size = x.shape[0]

    if isinstance(j, slice):
        _start, _stop = j.start, j.stop
        assert _stop <= size and _start < size
    else:
        assert 0 <= j < size

    from sympy.tensor.indexed import index_complement
    vars = index_complement(x, x[j])
    if len(vars) > 1:
        limits = limits[:i] + [(v,) for v in vars] + limits[i + 1:]
    else:
        limits[i] = tuple(vars)

    return Equal(self, Expectation(Expectation(expr | Equal(x[j], x[j].random_argument), *limits), (x[j],)))


@prove
def prove(Eq):
    from Lemma import Random, Real, Tensor

    # this is the proof of the law of iterated expectations
    # https://en.wikipedia.org/wiki/Law_of_total_expectation
    n = Symbol(domain=Range(2, oo))
    i = Symbol(domain=Range(1, n))
    x = Symbol(real=True, shape=(oo,), random=True)
    f = Function(real=True, shape=())
    Eq << apply(Expectation(f(x[:n])), slice(0, i))

    Eq << Eq[-1].this.rhs.find(f[~Sliced]).apply(Tensor.SEq_Append, i)

    Eq << Eq[-1].this.rhs.find(Expectation).apply(Random.All_Eq_Integral_SMulProb_Cond.Measurable.SinglePSpacePi)



    Eq << Eq[-1].this.rhs.apply(Random.All_Eq_Integral_SMulProb_Cond.Measurable.SinglePSpacePi)

    Eq << Eq[-1].this.find(Mul[Integral]).apply(Real.Mul_Integral.eq.Integral_Mul)

    Eq << Eq[-1].this.find(Pr[Conditioned]).apply(Random.All_EqProb_Cond.SinglePSpacePi)

    Eq << Eq[-1].this.find(And).apply(Tensor.Stack.UFn.Is.Stack)

    Eq << Eq[-1].this.rhs.apply(Real.Integral_UFnProd.eq.Integral)

    Eq << Eq[-1].this.lhs.apply(Random.All_Eq_Integral_SMulProb_Cond.Measurable.SinglePSpacePi)

    Eq << Eq[-1].this.find(f[~Sliced]).apply(Tensor.SEq_Append, i)

    # https://spinningup.openai.com/en/latest/spinningup/extra_pg_proof2.html



if __name__ == '__main__':
    run()
# created on 2023-03-31
# updated on 2023-04-01
