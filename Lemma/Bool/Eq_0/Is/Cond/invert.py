from util import *


@apply
def apply(given):
    cond, S[0] = given.of(Equal[Bool])
    return cond.invert()


@prove
def prove(Eq):
    from Lemma import Bool

    a, b = Symbol(real=True)
    Eq << apply(Equal((a > b).toNat, 0))

    Eq << Bool.Imp.et.Imp.Iff.apply(Eq[0])

    Eq << Eq[-2].this.lhs.apply(Bool.Not.EqToNat_0.invert)

    Eq << Eq[-1].this.rhs.apply(Bool.Not.EqToNat_0)




if __name__ == '__main__':
    run()
# created on 2023-11-05
