from util import *


@apply(given=True)
def apply(given_equality, ne_zero):
    et = ne_zero.of(Unequal[Pr, 0])

    (x, y), S[x] = given_equality.of(Equal[Conditioned])
    y, y_var = y.of(Equal)

    vars = {eq.of(Equal)[0] for eq in et.of(And)}

    assert x in vars and y in vars
    return Equal(y | x, y)


@prove
def prove(Eq):
    from Lemma import Random

    x, y = Symbol(real=True, random=True)
    Eq << apply(Equal(x | y, x), Unequal(Pr(x, y), 0))

    Eq << Random.Have.et.Have.All_NeProb_Joint1_2_0.SinglePSpacePi.apply(Eq[1])



    Eq << Random.EqGetPiCondPreimageS.Ne_0.MeasurableSet.MeasurableSet.Measurable.Indep.symm.apply(Eq[0], Eq[-2])


if __name__ == '__main__':
    run()
# created on 2021-07-16
