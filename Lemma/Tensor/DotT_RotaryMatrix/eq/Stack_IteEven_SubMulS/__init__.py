from util import *


@apply(given=True)
def apply(eq_theta, eq_R, Q, K, V):
    from Lemma.Tensor.DotRotaryMatrix.eq.Stack_IteEven_SubMulS import extract
    (Ri, d), b, (i, j, k) = extract(eq_R)
    (S[k], (S[b], ((S[i], (S[i], S[0], S[d / 2])), S[d]))), (θ, S[k]) = eq_theta.of(Equal[Symbol * Symbol ** (-2 * Stack / Symbol), Indexed])
    n = Q.shape[0]
    return Equal(
        Softmax((Stack[i:n](Ri @ Q[i]) @ Stack[i:n](Ri @ K[i]).T) / sqrt(d)) @ V,
        Stack[j:d, i:n](Sum[k:n](V[k, j] * Exp(S[K[k, ::2] * Q[i, ::2] + K[k, 1::2] * Q[i, 1::2], K[k, ::2] * Q[i, 1::2] - Q[i, ::2] * K[k, 1::2]] @ [cos(θ[k - i]), sin(θ[k - i])] / sqrt(d))) / ReducedSum(Exp((Q[i] @ Ri.T @ Stack[i:n](Ri @ K[i]).T) / sqrt(d)))))

@prove
def prove(Eq):
    from Lemma import Tensor, Finset, Bool, Nat, Matrix
    from Lemma.Tensor.DotRotaryMatrix.eq.Stack_IteEven_SubMulS import rotary_matrix
    # n denotes sequence length (seq_length)
    # b denotes 10000
    n, b = Symbol(integer=True, positive=True)
    # d denotes embedding size which must be even
    d = Symbol(integer=True, positive=True, even=True)
    # i denotes token index
    # j denotes row index
    # k denotes column index
    i, j, k = Symbol(integer=True)
    Q, K, V = Symbol(shape=(n, d), real=True)
    # R denotes rotary matrix function
    R = Function(shape=(d, d), real=True)
    T = Symbol(shape=(n, n), real=True)
    θ = Symbol(shape=(n, d / 2), real=True)
    Eq << apply(
        Equal(θ[k], k / b ** (Stack[i:d / 2](i) * 2 / d)),
        Equal(R(i), rotary_matrix(d, b, i, j, k)),
        Q, K, V)

    Eq << Eq[-1].lhs.this.apply(Matrix.MulSoftmaxDivMul_T_Sqrt.eq.Stack_DivSumS, i, j, k)

    Eq << Eq[-1].this.find(Sum).apply(Finset.Sum.eq.SumRange, simplify=None)

    Eq << Tensor.DotT.eq.RotaryMatrixGet_Sub.of.Eq_Stack_Mul.Ge.interleave.apply(Eq[1]).subs(j, k)

    Eq.final = Eq[-2].subs(Eq[-1])

    Eq << Tensor.DotRotaryMatrix.eq.Stack_IteEven_SubMulS.apply(Eq[1], K[k])

    Eq << Eq[-1].subs(i, k - i)

    Eq << Tensor.Dot.of.Eq.left.apply(Eq[-1], Q[i])

    Eq << Eq[-1].this.rhs.apply(Tensor.Dot.eq.Sum_MulGetS)

    Eq << Eq[-1].this.find(Sum).apply(Finset.SumRange.eq.Sum_UFnAddMul2)

    Eq << Eq[-1].this.find(Sum).apply(Finset.SumRange.eq.Sum_UFnAddMul2)

    Eq << Eq[-1].this.rhs.apply(Finset.AddSumS.eq.Sum_Add_Sum)

    Eq << Eq[-1].this.find(Mul[Add]).apply(Nat.Mul_Add.eq.AddMulS)

    Eq << Eq[-1].this.find(Mul[Add]).apply(Nat.Mul_Add.eq.AddMulS)

    Eq << Eq[-1].this.rhs.expr.args[1:3].apply(Nat.AddMulS.eq.Mul_Add)

    Eq.matmul_QRK = Eq[-1].this.rhs.expr.args[1:].apply(Nat.AddMulS.eq.Mul_Add)

    Eq << Eq[2].find(BlockMatrix @ BlockMatrix).this.apply(Tensor.DotAppendSHstackS.eq.AppendHstackSAddSDotS)

    Eq << Eq[-1].this.rhs.find(MatMul).apply(Tensor.Dot.eq.Sum_MulGetS)

    Eq << Eq[-1].this.rhs.find(MatMul).apply(Tensor.Dot.eq.Sum_MulGetS)

    Eq << Eq[-1].subs(Eq[0].subs(k, k - i)[j])

    Eq << Eq[-1].this.rhs.apply(Finset.AddSumS.eq.Sum_Add_Sum)

    Eq << Bool.Eq.of.Eq.Eq.apply(Eq[-1], Eq.matmul_QRK)

    Eq << Eq.final.subs(Eq[-1].reversed)





if __name__ == '__main__':
    run()
# created on 2023-05-30
# updated on 2023-09-16
from . import interleave
