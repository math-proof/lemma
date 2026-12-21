from util import *


@apply(given=True)
def apply(eq):
    (((((A, i), (S[i], (S[i], W))), (S[i], S[0], (n, S[W]))), (A[i + n - W, i + n - W:], (S[i], S[0], S[W]))), (sliced, (S[i], S[0], S[n]))), z = \
    eq.of(Equal[
        BlockMatrix[
            Stack[
                Exp[Sliced[Indexed, Tuple[Add]]],
                Tuple[Expr - Expr]],
            Stack[
                BlockMatrix[
                    Exp,
                    Zeros
                ],
            ]
        ] / Stack[Ones * ReducedSum[Exp]]])

    if W.func is Min:
        u, = [arg for arg in W.args if arg != n]
    else:
        u = W
    assert sliced == A[i, i:Min(n, i + u)]
    assert n >= 2 and u >= 2

    return Equal(softmax(A + (BandPart[0, u - 1](Ones(n, n)) - 1) * oo), BlockMatrix(
        Stack[i:n - W](BlockMatrix(Zeros(i), z[i], Zeros(n - i - W))),
        Stack[i:W](BlockMatrix(Zeros(n - W + i), z[i + n - W, :W - i]))))


@prove
def prove(Eq):
    from Lemma import Tensor, Set, Bool, Nat, Vector, Int, Matrix

    n, u = Symbol(domain=Range(2, oo))
    A = Symbol(shape=(n, n), real=True)
    i = Symbol(integer=True)
    z = Symbol(shape=(n, Min(n, u)), real=True)
    Eq << apply(Equal(z, BlockMatrix(
        Stack[i:n - Min(n, u)](Exp(A[i, i:i + Min(n, u)])),
        Stack[i:Min(n, u)](BlockMatrix(Exp(A[i + n - Min(n, u), n - Min(n, u) + i:]), Zeros(i)))) / Stack[i:n](Ones(Min(n, u)) * ReducedSum(Exp(A[i, i:Min(n, i + u)])))))

    i = Eq[1].find(Stack).variable
    Ξ = Symbol(Eq[1].find(BandPart))
    Eq.ksi_def = Ξ.this.definition

    Eq << Matrix.XEqExpAdd_MulSub_Get1_InftyOdotExp.apply(exp(A) * Ξ).reversed

    a_quote = Symbol(Eq[-1].lhs.arg)
    Eq.a_quote_def = a_quote.this.definition

    Eq.a_quote_exp = Eq[-1].subs(Eq.a_quote_def.reversed)

    z = Symbol(Eq[1].lhs)
    Eq.z_def = z.this.definition

    Eq << Eq.z_def.subs(Eq.ksi_def.reversed, Eq.a_quote_def.reversed)

    Eq << Eq[-1][i]

    Eq << Eq[-1].this.rhs.apply(Tensor.Softmax.eq.DivExp_KeepdimSumExp)

    Eq.zi_def = Eq[-1].this.rhs.subs(Eq.a_quote_exp[i])

    Eq << Eq.ksi_def[i].this.find(BandPart).defun()

    Eq.ksi_def = Eq[-1].this.rhs.expr.apply(Bool.Bool.eq.Ite)

    Eq << Eq.zi_def.find(ReducedSum).this.subs(Eq.ksi_def)

    Eq << Eq[-1].this.rhs.apply(Vector.Sum.eq.Sum_Get)

    Eq << Eq[-1].this.find(Element).apply(Set.In_Icc.Is.InAdd, i)

    Eq << Eq[-1].this.rhs.apply(Tensor.Sum.eq.ReducedSum)

    Eq << Eq[-1].this(i).find(Max).simplify()

    Eq << Eq.zi_def.subs(Eq[-1])

    Eq << Eq[-1].this.rhs.find(Indexed).defun()

    Eq << Eq[-1].this.find(BandPart).defun()

    Eq << Eq[-1].this.find(functions.Bool).apply(Bool.Bool.eq.Ite)

    j = Eq.ksi_def.rhs.variable
    Eq << Eq[-1][j]

    Eq.zij_def = Eq[-1].this.find(Mul).apply(Nat.Mul_Ite.eq.Ite_MulS)

    z_dquote = Symbol('z^\"', Eq[1].rhs)
    Eq.z_dquote_def = z_dquote.this.definition

    Eq.zi_dquote_def = Eq.z_dquote_def[i]

    Eq << Eq.zi_dquote_def[j]

    Eq << Eq[-1].this.find(ExprCondPair).expr.apply(Bool.Ite__Ite.eq.IteAnd_Not__Ite, i=0)

    Eq << Eq[-1].this.find(And).apply(Set.Cond.Cond.Is.In.Ico, simplify=None)

    Eq << Eq[-1].this.find(Element).apply(Int.In_Icc.Is.InSub, i, simplify=None)

    Eq << Eq[-1].this.rhs.apply(Bool.Ite_Ite.eq.Ite__Ite)

    Eq.zij_dquote_def = Eq[-1].this.rhs.apply(Bool.Ite__Ite.eq.IteAnd_Not__Ite, 1)

    Eq.zi_quote_def = Eq[0][i]

    Eq << Eq.zi_quote_def[j - i]

    Eq << Eq.zij_dquote_def.this.rhs.subs(Eq[-1])

    Eq << Eq[-1].this(j).find(Symbol < Symbol).simplify()

    Eq << Eq[-1].this.find(And).apply(Bool.And.collect, cond=Eq[-1].find(Element))

    Eq << Eq[-1].this(i, j).find(And).apply(Set.Or.Or.Is.In.Ico.BandPart.upper.Min)

    Eq << Bool.Eq.Eq.Eq.apply(Eq.zij_def, Eq[-1])

    Eq << Tensor.Stack.of.All_Eq.fin.apply(Eq[-1], (j, 0, n), (i, 0, n))

    Eq << Bool.Eq.Eq.Eq.apply(Eq.z_dquote_def, Eq[-1])

    Eq << Bool.Eq.Eq.Eq.apply(Eq.z_def, Eq[-1])





if __name__ == '__main__':
    run()
# created on 2022-01-02

# updated on 2022-03-30
from . import upper_triangle
from . import tf
from . import upper_triangle_tf
from . import biased_upper_triangle_tf
from . import biased_upper_triangle
from . import bilinear_matrix_attention_biased_upper_triangle_tf
