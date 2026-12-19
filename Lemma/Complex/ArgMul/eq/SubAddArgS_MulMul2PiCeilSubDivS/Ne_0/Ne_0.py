from util import *


@apply(given=True)
def apply(is_nonzero_x, is_nonzero_y):
    x = is_nonzero_x.of(Unequal[0])
    y = is_nonzero_y.of(Unequal[0])
    s = Arg(x) + Arg(y)
    return Equal(Arg(x * y), s - Ceil(s / (2 * S.Pi) - S.One / 2) * 2 * S.Pi)


@prove
def prove(Eq):
    from Lemma import Int, Complex, Real

    x, y = Symbol(complex=True, given=True)
    Eq << apply(Unequal(x, 0), Unequal(y, 0))

    Eq << Int.GtAbs_0.of.Ne_0.apply(Eq[0])

    Eq << Int.GtAbs_0.of.Ne_0.apply(Eq[1])

    Eq.abs_is_positive = Eq[-1] * Eq[-2]

    Eq <<= Complex.Eq_MulNorm_ExpMulIArg.apply(x), Complex.Eq_MulNorm_ExpMulIArg.apply(y)

    Eq << Eq[-1] * Eq[-2]

    Eq << Complex.Arg.Eq.apply(Eq[-1])

    Eq << Complex.ArgMul.eq.Arg.Gt_0.apply(Eq.abs_is_positive, Mul(*Eq[-1].rhs.arg.args[2:]))

    Eq << Eq[-2].subs(Eq[-1])

    Eq << Eq[-1].this.rhs.arg.apply(Real.MulExpS.eq.ExpAdd)

    Eq << Eq[-1].this.rhs.apply(Complex.ArgExpMulI.eq.Sub_Mul_Ceil)


if __name__ == '__main__':
    run()
# created on 2018-10-25
