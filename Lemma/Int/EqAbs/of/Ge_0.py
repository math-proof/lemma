from util import *


@apply
def apply(given):
    x = given.of(Expr >= 0)
    return Equal(abs(x), x)


@prove
def prove(Eq):
    from Lemma import Int, Bool

    x = Symbol(real=True)
    Eq << apply(x >= 0)

    Eq << Eq[-1].this.lhs.apply(Int.Abs.eq.IteGe_0)

    Eq << Bool.Eq.EqIte.apply(Eq[-1], Eq[0])




if __name__ == '__main__':
    run()
# created on 2018-06-16
# updated on 2023-08-26
