from util import *


@apply(given=True)
def apply(eq_conditioned, swap=False):
    (y, x), S[y] = eq_conditioned.of(Equal[Conditioned])
    x, x_var = x.of(Equal)
    if swap:
        x, y = y, x
    return Equal(Covariance(x, y), Zeros(*x.shape).outer_product(Zeros(*y.shape)))


@prove
def prove(Eq):
    from Lemma import Random

    x, y = Symbol(real=True, random=True)
    Eq << apply(Equal(y | x, y))

    Eq << Eq[1].this.lhs.apply(Random.Cov.eq.Sub.Expect)

    Eq << Random.Expect_Mul.eq.Mul_Expect.Indep.apply(Eq[0])

    Eq << Eq[-1].reversed




if __name__ == '__main__':
    run()
# created on 2023-04-19
