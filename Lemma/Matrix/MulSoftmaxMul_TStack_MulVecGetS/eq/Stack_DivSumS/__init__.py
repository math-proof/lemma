from util import *



@apply(given=True)
def apply(eq_theta, eq_R, Q, K, V, j):
    from Lemma.Matrix.MulT_Rotary.eq.RotarySub import extract
    Rk, d, alpha, θ, b, k, i, *_ = extract(eq_theta, eq_R)
    n = Q.shape[0]
    Ri = Rk.subs(k, i)
    return Equal(
        Softmax((Stack[i:n](Ri @ Q[i]) @ Stack[i:n](Ri @ K[i]).T) / sqrt(d)) @ V,
        Stack[j:d, i:n](Sum[k:n](V[k, j] * Exp((S[K[k, :d / 2] * Q[i, :d / 2] + K[k, d / 2:] * Q[i, d / 2:], (K[k, :d / 2] * Q[i, d / 2:] - Q[i, :d / 2] * K[k, d / 2:])] @ [cos(θ[k - i]), sin(θ[k - i])]) / sqrt(d))) / ReducedSum(Exp((Q[i] @ Ri.T @ Stack[i:n](Ri @ K[i]).T) / sqrt(d)))))

@prove
def prove(Eq):
    from Lemma import Tensor, Finset, Nat, Matrix, Bool
    from Lemma.Matrix.MulT_Rotary.eq.RotarySub import rotary_matrix
    # n denotes sequence length (seq_length)
    # b denotes 10000
    n, b = Symbol(integer=True, positive=True)
    # d denotes embedding size which must be even
    d = Symbol(integer=True, positive=True, even=True)
    # R denotes rotary matrix
    R = Function(shape=(d, d), real=True)
    θ = Symbol(shape=(n, d / 2), real=True)
    # k, t denote token index
    # i denotes row index
    i, j, k, t = Symbol(integer=True)
    Q, K, V = Symbol(shape=(n, d), real=True)
    # λ denotes scaling factor
    λ = Symbol(real=True)
    Eq << apply(*rotary_matrix(R, θ, d, b, k, i, λ), Q, K, V, j)

    Eq << Eq[-1].lhs.this.apply(Matrix.MulSoftmaxDivMul_T_Sqrt.eq.Stack_DivSumS, i, j, k)

    Eq << Eq[-1].this.find(Sum).apply(Finset.Sum.eq.SumRange, simplify=None)

    Eq << Matrix.MulT_Rotary.eq.RotarySub.transpose.apply(*Eq[:2], i)

    Eq.final = Eq[-2].subs(Eq[-1])

    Eq << Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend.apply(*Eq[:2], K[i])

    Eq << Eq[-1].subs(k, k - t).subs(i, k).subs(t, i)

    Eq << Tensor.Dot.of.Eq.left.apply(Eq[-1], Q[i])

    Eq << Eq[-1].subs(Eq[0].subs(k, k - i))

    Eq << Eq[-1].this.rhs.apply(Tensor.Dot.eq.Sum_MulGetS)

    Eq << Eq[-1].this.find(Sum[2]).apply(Finset.SumIco.eq.Sum_UFnAdd, d / 2)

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

    Eq << Bool.Eq.Eq.Eq.apply(Eq[-1], Eq.matmul_QRK)

    Eq << Eq.final.subs(Eq[-1].reversed)





if __name__ == '__main__':
    run()
# created on 2023-06-09
# updated on 2023-09-16
from . import rotary2d
from . import rotary3d
from . import interleave
