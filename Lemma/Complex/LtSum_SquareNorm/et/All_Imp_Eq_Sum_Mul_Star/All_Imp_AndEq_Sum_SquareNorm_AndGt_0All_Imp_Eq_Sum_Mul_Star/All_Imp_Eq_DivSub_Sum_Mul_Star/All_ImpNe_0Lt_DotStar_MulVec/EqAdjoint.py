from util import *


@apply(given=True)
def apply(eq, infer, eq_piece, All_And):
    A, S[A] = eq.of(Equal[Adjoint])
    x, S[(~x) @ A @ x] = infer.of(Imply[Unequal[0], Expr > 0])
    (j, i), ((L, S[i], S[j]), (sub, S[L[j, j]])) = \
    eq_piece.of(Less >> Equal[Indexed, Expr / Expr])

    S[A[i, j]], (S[L[i, :j]], S[L[j, :j]]) = sub.of(Expr - Expr @ Conjugate)

    (S[Equal(A[i, i], Norm(L[i,:i + 1]) ** 2)], S[Element(L[i, i], Interval.open(0, oo))], S[All[j:i](Equal(A[i, j], L[i, :j + 1] @ ~L[j, :j + 1]) & Element(L[i, j], S.Complexes))]), (S[i], S[0], t) = \
    All_And.of(All[And])

    return A[t, t] > Norm(L[t, :t]) ** 2, All[j:t](Equal(A[t, j], L[t, :j + 1] @ ~L[j, :j + 1]) & Element(L[t, j], S.Complexes))

@prove
def prove(Eq):
    from Lemma import Finset, Bool, Tensor, Nat, Complex, Set

    n = Symbol(domain=Range(10, oo))
    A = Symbol(shape=(n, n), complex=True)
    x = Symbol(shape=(n,), complex=True)
    L = Symbol(shape=(n, n), super_complex=True)
    i, j = Symbol(integer=True)
    t = Symbol(domain=Range(3, n))
    Eq << apply(Equal(~A.T, A),
        Imply(Unequal(x, Zeros(n)), (~x) @ A @ x > 0),
        Imply(j < i, Equal(L[i, j], (A[i, j] - L[i, :j] @ ~L[j, :j]) / L[j, j])),
        All[i:t](And(
            Element(L[i, i], Interval.open(0, oo)),
            Equal(A[i, i], Norm(L[i,:i + 1]) ** 2),
            All[j:i](And(
                Element(L[i, j], S.Complexes),
                Equal(A[i, j], L[i,:j + 1] @ ~ L[j,:j + 1]))))))

    Eq << Set.All_And_All.All_And.apply(Eq[3])

    Eq.Aii_def, Eq.Lii_is_positive = Set.All_And_All.All_And.apply(Eq[-2])

    Eq.Aij_def, Eq.Lij_is_complex = Set.All_And_All.All_And.apply(Eq[-1])

    Eq << Bool.All_And.All.All.apply(Eq.Lii_is_positive, Eq.Lij_is_complex)

    Eq << Eq[2].subs(i, t).subs(j, i)

    Eq << Bool.All_Imp.All_Imp.apply(Eq[-1], i)

    Eq << Bool.All_And.All.All.apply(Eq[-1], Eq[-3])

    Eq << Complex.All_AndIn_UnivEq_Sum_Mul_Conj.All_And_AndIn_PropertyComplexOfReal_Ioi0All_In_Univ.main.apply(Eq[-1])

    Eq << Eq[1].subs(x, BlockMatrix(x[:t], 1, Zeros(n - t - 1)))

    Eq << Eq[-1].this.lhs.apply(Nat.Ne.given.Any.Ne)

    Eq << Eq[-1].this.lhs.apply(Bool.Any_UFn.given.UFnUFn, i, t)

    Eq << Eq[-1].this.lhs.args[:2].apply(Tensor.Dot.eq.Stack_Sum_MulGetS)

    Eq << Eq[-1].this.lhs.apply(Tensor.Dot.eq.Sum_MulGetS)

    Eq << Eq[-1].this.find(Mul[Add]).apply(Nat.Mul_Add.eq.AddMulS)

    Eq << Eq[-1].this.find(Sum[2]).apply(Finset.Sum_Add.eq.AddSumS)

    Eq << Eq[-1].this.find(Sum[2]).limits_subs(j, i)

    Eq << Eq[-1].this.find(Sum + Sum).args[1:3].apply(Finset.AddSumS.eq.Sum_Add_Sum)

    Eq << Eq[-1].subs(Eq[0][i, t].reversed)

    Eq << Eq[-1].this.find(Sum[~Mul]).apply(Finset.Mul_Sum.eq.Sum_Mul)

    Eq << Eq[-1].this.find(Sum[2]).apply(Finset.Sum.eq.Add.split.limits)

    Eq << Eq[-1].this.lhs.args[1:3].apply(Finset.AddSumS.eq.Sum_Add_Sum)

    # converting A[j, i] to ~A[i, j] if j < i
    Eq << Eq[-1].subs(Eq[0][j, i].reversed)

    Eq << Eq[-1].this.find(Sum[2]).apply(Finset.Sum.limits.swap.intlimit)

    # converting all A expression to L expression: A[i, j] = L[i, j] + .... if i < j
    Eq << Bool.All.All_And.apply(Eq[5]).limits_subs(j, i)

    Eq << Bool.All.All.All_Eq.apply(Eq[-1], Eq[-2])

    Eq << Bool.All.All.All_Eq.apply(Eq.Aii_def, Eq[-1])

    Eq << Eq.Aij_def.this.apply(Bool.All.limits.swap.intlimit)

    Eq << Bool.All.All.All_Eq.apply(Eq[-1], Eq[-2])

    Eq << Eq[-1].this.find(Indexed * Norm ** 2 * Conjugate).args[::2].apply(Complex.Mul.Conj.eq.Square.Abs)

    Eq << Eq[-1].this.lhs.find(Add).args[:2].apply(Complex.Add.eq.Mul.Re)

    Eq << Eq[-1].this.lhs.find(Sum[~Add, Tuple, Tuple]).apply(Complex.Add.eq.Mul.Re)

    Eq << Eq[-1].this.lhs.find(Sum[Re]).apply(Finset.Sum.limits.separate)

    Eq << Eq[-1].this.lhs.find(Sum[Re]).apply(Complex.Sum.eq.Re)

    Eq << Eq[-1].this.lhs.find(Conjugate * ~Sum).apply(Tensor.Sum.eq.Dot, simplify=1)

    Eq << Eq[-1].this.lhs.find(Sum[Re]).limits_subs(j, i, simplify=None)

    Eq << Eq[-1].this.lhs.find(Re).apply(Complex.Re.Conj)

    Eq << Eq[-1].this.lhs.args[1:].apply(Finset.AddSumS.eq.Sum_Add_Sum)

    Eq << Eq[-1].this.find(Sum).expr.args[1:].apply(Complex.Add.eq.Re)

    Eq << Eq[-1].this.find(Re[~Add]).apply(Nat.AddMulS.eq.Mul_Add)

    Eq << Eq[-1].this.find(Re, Add).apply(Tensor.Add.eq.Dot)

    Eq << Eq[-1].this.find(Re, Add).apply(Tensor.Add.eq.Dot.Block)

    Eq << Eq[-1].this.find(BlockMatrix[Conjugate]).apply(Complex.Block.eq.Conj)

    Eq << Finset.Gt_0.of.All_IsPositive.Gt_0.Cholesky.apply(Eq.Lii_is_positive, Eq[-1])





if __name__ == '__main__':
    run()
# created on 2023-06-22
# updated on 2023-09-18
