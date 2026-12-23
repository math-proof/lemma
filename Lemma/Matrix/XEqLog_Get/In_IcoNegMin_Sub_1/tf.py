from util import *


@apply(given=True)
def apply(eq_z, eq_z_quote, el):
    (((((A, i), (S[0], S[i + 1])), (S[i], S[0], l)), (A[i + l - 1, i:i + l], (S[i], S[0], (n, S[l])))), (A[i, relu(i - l + 1):i + 1], (S[i], S[0], S[n]))), z_quote = \
    eq_z_quote.of(Equal[
        BlockMatrix[
            Stack[
                BlockMatrix[
                    NegativeInfinity * Ones,
                    Sliced[Indexed]
                ],
                Tuple[Expr - 1]
            ],
            Stack[Tuple[Expr + 1 - Expr]]
        ] - Stack[Ones * Log[ReducedSum[Exp]]]])

    (S[A], (([S[l - 1]], [S[0]]), S[oo])), z = eq_z.of(Equal[Softmax[Add[Mul[BandPart[Ones] - 1]]]])

    assert n >= 2 and l >= 2 and l <= n

    (h, i), (S[i], S[l - 1]) = el.of(Element[Indexed, Range[-Min, 1]])

    return Equal(log(z[i, h[i] + i]), z_quote[i, h[i] + l - 1])


@prove
def prove(Eq):
    from Lemma import Set, Bool, Nat, Matrix, Vector

    n = Symbol(domain=Range(2, oo))
    l = Symbol(domain=Range(2, n + 1))
    h = Symbol(integer=True, shape=(n,))
    A = Symbol(shape=(n, n), real=True)
    z = Symbol(shape=(n, n), extended_real=True)
    z_quote = Symbol(shape=(n, l), extended_real=True)
    i = Symbol(integer=True)
    Eq << apply(
        Equal(z, softmax(A + (BandPart[l - 1, 0](Ones(n, n)) - 1) * oo)),
        Equal(z_quote, BlockMatrix(
            Stack[i:l - 1](BlockMatrix(-oo * Ones(l - i - 1), A[i, :i + 1])),
            Stack[i:n - l + 1](A[i + l - 1, i:i + l])) - Stack[i:n](Ones(l) * Log(ReducedSum(Exp(A[i, relu(i + 1 - l):i + 1]))))),
        Element(h[i], Range(-Min(i, l - 1), 1)))

    Eq << Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.lower_triangle_tf.apply(Eq[1])

    Eq << Bool.Eq.Eq.Eq.apply(Eq[0], Eq[-1])

    i = Eq[2].lhs.index
    Eq << Eq[-1][i]

    Eq.eq = Eq[-1][i + h[i]]

    Eq.ge_relu, Eq.lt_1 = Set.Ge.Le_Sub_1.of.In_Ico.apply(Eq[2])

    Eq << Eq.ge_relu.this.find(Min).args[0].apply(Nat.Expr.eq.IteGe, upper=n - 1)

    Eq << Eq[-1].this(i).find(GreaterEqual).simplify()

    Eq << -Eq[-1]

    Eq.ge = -Nat.Le.of.Le.relax.apply(Eq[-1], upper=l - 1)

    Eq << Bool.BFn.of.BFnIte.Cond.apply(Eq.ge, Eq.eq, invert=True)

    Eq << Bool.BFn.of.BFnIte.Cond.apply(Eq.lt_1, Eq[-1])

    Eq << Nat.Eq.Eq.UFn.apply(Eq[-1], log)

    Eq.loss = -Vector.Sum.All_Eq.apply(Eq[3] * (1 + log(1 - h[i] / 2)), (i, 0, n))


if __name__ == '__main__':
    run()
# created on 2021-12-17
# updated on 2022-03-30
