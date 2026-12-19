from util import *


@apply(given=True)
def apply(self):
    x, z = self.of(Equal[Exp[ImaginaryUnit * Expr]])
    return Equal(x, Arg(z) + Ceil(x / (S.Pi * 2) - S.One / 2) * S.Pi * 2)


@prove
def prove(Eq):
    from Lemma import Complex

    x = Symbol(real=True)
    z = Symbol(complex=True)
    Eq << apply(Equal(z, exp(x * S.ImaginaryUnit)))

    Eq << Eq[1].subs(Eq[0])

    Eq << Eq[-1].this.find(Arg).apply(Complex.ArgExpMulI.eq.Sub_Mul_Ceil)


if __name__ == '__main__':
    run()
# created on 2019-04-22
