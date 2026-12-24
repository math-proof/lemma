from util import *


@apply(given=True)
def apply(eq, infer, L, i, j):
    A, S[A] = eq.of(Equal[Adjoint])
    x, S[(~x) @ A @ x] = infer.of(Imply[Unequal[0], Expr > 0])
    assert L.is_complex
    return Exists[L](Equal(A, L @ ~L.T) & Equal(L[i, j], Piecewise(((A[i, j] - L[i, :j] @ ~L[j, :j]) / L[j, j], j < i), (sqrt(A[i, i] - Norm(L[i, :i]) ** 2), Equal(j, i)), (0, True))))

@prove
def prove(Eq):
    from Lemma import Bool, Tensor, Matrix, Nat

    n = Symbol(integer=True, positive=True)
    A = Symbol(shape=(n, n), complex=True)
    x = Symbol(shape=(n,), complex=True)
    L = Symbol(shape=(n, n), complex=True)
    i, j = Symbol(integer=True)
    Eq << apply(Equal(~A.T, A),
               Imply(Unequal(x, Zeros(n)), ~x @ A @ x > 0), L, i, j)

    L_quote = Symbol(super_complex=True, shape=(n, n))
    Eq << Exists[L_quote](Eq[2].find(Equal[Indexed])._subs(L, L_quote), plausible=True)

    Eq << Bool.Any_Eq_Ite.And_AndImpS_Any_Eq.apply(Eq[-1])

    Eq << Eq[-1].this.rhs.simplify()

    Eq <<= Bool.Imp.All_Imp.implicit_x.apply(Eq[-3]), Bool.FunctionEq.FunctionEq.apply(Eq[-2])

    Eq <<= Nat.All.All.domain_defined.apply(Eq[-2]), Eq[-1].this.rhs.simplify()

    Eq <<= Eq[-2].this(i).find(Min).simplify(), Bool.Imp.Cond.main.apply(Eq[-1])

    Eq <<= Eq[-2].this(j).expr.args[1].args[0].apply(Tensor.SEq_Append, i + 1), Eq[-1].this(i).apply(Tensor.Any.limits.pop.Slice)

    Eq <<= Eq[-2].this(j).expr.simplify(), Eq[-1].this.apply(Bool.Any.limits.swap)

    Eq << Eq[-1].this.apply(Bool.Any.limits.separate)

    Eq << Eq[-2].this(i).expr.apply(Tensor.Any.limits.pop.Slice)

    Eq << Eq[-1].this.expr.apply(Bool.Any.limits.swap)

    Eq << Eq[-1].this(j).expr.apply(Bool.Any.limits.separate)

    Eq << Eq[-1].this(j).expr.apply(Tensor.Any.limits.pop.Slice)

    Eq << Eq[-1].this.expr.apply(Bool.Any.limits.swap)

    Eq << Eq[-1].this(j).expr.apply(Bool.Any.limits.separate)

    Eq << Bool.Any_And.Any.All.apply(Eq[0] & Eq[1], Eq[3], simplify=None)

    Eq << Eq[-1].this.expr.apply(Matrix.Eq_Mul_Adjoint.of.All_Eq_Ite__Ite_Sqrt_0.All_Lt0Dot_MulVec.EqAdjoint, simplify=False, ret=0)

    Eq << Nat.Any.Any.exists_of_exists_apply.apply(Eq[2], L, L_quote)





if __name__ == '__main__':
    run()
# created on 2023-07-01
# updated on 2023-07-02
