from util import *


@apply(given=True)
def apply(eq_R):
    from Lemma.Matrix.MulRotary.eq.Fun_IteEqModular_20SubMulS__AddMulSGet import extract
    (Ri, d), b, (i, j, k) = extract(eq_R)
    return Equal(Ri.T, Ri ^ -1)

@prove
def prove(Eq):
    from Lemma import Tensor, Int, Matrix
    from Lemma.Matrix.MulRotary.eq.Fun_IteEqModular_20SubMulS__AddMulSGet import rotary_matrix
    # b denotes 10000
    b = Symbol(integer=True, positive=True)
    # d denotes embedding size which must be even
    d = Symbol(integer=True, positive=True, even=True)
    # i denotes token index
    # j denotes row index
    # k denotes column index
    i, j, k = Symbol(integer=True)
    # R denotes rotary matrix
    R = Function(shape=(d, d), real=True)
    Eq << apply(Equal(R(i), rotary_matrix(d, b, i, j, k)))

    Eq << Matrix.MulT_Rotary.eq.Rotary__Sub.of.SMul.Ge.interleave.apply(Eq[0])

    Eq << Eq[-1].subs(j, i)

    Eq << Eq[0].subs(i, 0)

    Eq << Eq[-1].this.find(Piecewise).apply(Int.Ite.eq.AddMulS)

    Eq << Eq[-1].this.rhs.apply(Tensor.Stack.Delta.eq.Eye)

    Eq << Eq[-4].subs(Eq[-1])

    Eq << Tensor.EqInv.of.Eq_Dot.apply(Eq[-1])





if __name__ == '__main__':
    run()
# created on 2023-06-03
# updated on 2023-09-16
