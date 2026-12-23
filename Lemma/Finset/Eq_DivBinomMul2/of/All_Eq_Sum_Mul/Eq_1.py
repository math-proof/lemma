from util import *


@apply
def apply(eq, eq1):
    from Lemma.Finset.Gt_0.of.Eq.Eq.catalan import is_catalan_series
    Cn, n = is_catalan_series(eq, eq1)
    return Equal(Cn, binomial(n * 2, n) / (n + 1))


@prove
def prove(Eq):
    from Lemma import Real, Finset, Set, Bool, Complex, Rat, Nat, Tensor, Vector

    n, k = Symbol(integer=True)
    # n = Symbol(integer=True, nonnegative=True)
    C = Symbol(shape=(oo,), integer=True)
    Eq << apply(Equal(C[0], 1),
                Equal(C[n + 1], Sum[k:n + 1](C[k] * C[n - k])))

    @Function(extended_real=True)
    def g(x):
        return Sum[n:oo](C[n] * x ** n)
    x = Symbol(domain=Interval(0, S.One / 4, left_open=True))
    Eq.g_definition = g(x).this.defun()

    Eq << Eq[1] * x ** n

    Eq << Vector.Sum.All_Eq.apply(Eq[-1], (n, 0, oo))

    Eq << Real.Mul.Sum.eq.Sum.Sum.apply(C, C, n=n, k=k, x=x)

    Eq << Bool.Eq.Eq.Eq.apply(Eq[-2], Eq[-1])

    Eq << Eq.g_definition ** 2

    Eq.g_squared = Bool.Eq.Eq.Eq.apply(Eq[-2], Eq[-1])

    Eq << Eq.g_definition.this.rhs.apply(Finset.SumIco.eq.Add_SumIco.of.Lt)

    Eq << Eq[-1].subs(Eq[0])

    Eq << Eq[-1] - 1

    Eq << Eq[-1].this.rhs.apply(Finset.SumIco.eq.Sum_UFnAdd, 1)

    Eq << Eq.g_squared * x

    Eq << Eq[-1].this.lhs.apply(Finset.Mul_Sum.eq.Sum_Mul)

    Eq << Bool.Eq.Eq.Eq.apply(Eq[-1], Eq[-3])

    Eq << Tensor.Eq_0.of.Eq.apply(Eq[-1])

    Eq.ou = Complex.In_FinsetDivS_Mul2.of.Eq0Add_Mul_Square.Ne_0.apply(Unequal(x, 0, evaluate=False), Eq[-1], x=g(x), simplify=False)

    Eq.negative_sqrt = Eq.ou.args[0].copy(plausible=True)

    Eq.positive_sqrt = Any[x:x < S.One / 4](Eq.ou.args[1], plausible=True)

    x_quote = Symbol(domain=Interval(0, S.One / 4, left_open=True, right_open=True))
    x_var = Eq.positive_sqrt.variable
    Eq.positive_sqrt_quote = Eq.positive_sqrt.limits_subs(x_var, x_quote)

    Eq << Derivative[x_quote](Eq.positive_sqrt_quote.rhs).this.doit()

    Eq << Less(Eq[-1].rhs, 0, plausible=True)

    Eq << Eq[-1].this.lhs.subs(Eq[-2].reversed)

    Eq << Real.Gt.of.Lt_0.monotony.apply(Eq[-1])

    Eq << Bool.Any.Any_Eq.All.apply(Eq.positive_sqrt_quote, Eq[-1], reverse=True)

    Eq.any_gt = Set.Any.Any.exists_mem_icc_of_exists_mem_ico_subst.apply(Eq[-1], x_quote, x)

    Eq << Real.EqGrad.of.Eq.apply(Eq.g_definition, (x,), simplify=None)

    Eq << Eq[-1].this.rhs.apply(Real.Grad.eq.Sum)

    Eq << Eq[-1].this.rhs.apply(Finset.Sum.eq.AddSumS, cond={0})

    Eq.g_derivative = Eq[-1].this.rhs.apply(Finset.Mul_Sum.eq.Sum_Mul)

    Eq << Finset.Gt_0.of.Eq.Eq.catalan.apply(Eq[0], Eq[1])

    Eq << Eq[-1] * x ** (n - 1)

    Eq << Finset.Gt.Sum.Mul.of.Gt.apply(Eq[-1], (n, 0, oo))

    Eq << Eq[-1].this.lhs.subs(Eq.g_derivative.reversed)

    Eq << Real.Le.of.Gt_0.monotony.apply(Eq[-1])

    Eq << Eq.ou.subs(x, S.One / 4)

    Eq << Eq[-2].subs(Eq[-1])

    Eq << Bool.Any_And.Any.All.apply(Eq[-1], Eq.any_gt)

    Eq << ~Eq.positive_sqrt

    Eq << Set.Or_NotIn.All.apply(Eq[-1])

    Eq << Eq[-1].subs(x_var, x)

    Eq << Eq[-1].this.find(NotElement).apply(Set.Or.of.NotIn_Icc)

    Eq << Eq[-1].this.args[1].apply(Nat.Eq.of.Ge.In_Icc)

    Eq.all_ne = Bool.All.All_OrNot.apply(Eq[-1], wrt=x)

    Eq << Eq.ou.apply(Bool.All.et.All.All.forall_split_q_not_q, cond=x < S.One / 4)

    Eq << Bool.Cond.of.And.apply(Eq[-1], index=1)

    Eq << Set.Or_NotIn.All.OfImp.apply(Eq[-1], Eq[-1].variable, x)

    Eq << Eq[-1].this.find(NotElement).simplify()

    Eq << Bool.All.All_OrNot.apply(Eq[-1], wrt=x)

    Eq <<= Eq.all_ne & Eq[-1]

    Eq << Bool.All.All_And.apply(Eq[-1], index=0)

    Eq << Set.Or_NotIn.All.apply(Eq[-1])

    Eq << Nat.All.forall_const_of_true.apply(Eq[-1], x)

    Eq << Set.Or_NotIn.All.apply(Eq[-1])

    Eq << Eq.negative_sqrt.apply(Bool.All.given.All.AllNot, cond=x < S.One / 4)

    Eq << Bool.And_And.given.And.Cond.apply(Eq[-1])

    Eq << Set.All.All_Or_NotIn.apply(Eq[-1])

    Eq << Eq[-1].this.args[1].apply(Set.NotIn.given.Or.Icc)

    Eq << Real.Pow.eq.Sum.Binom.apply((1 - 4 * x) ** (S.One / 2), n=n)

    Eq << Eq[-1].this.rhs().find(Binomial).apply(Finset.Binom.eq.Mul.half)

    Eq << Eq[-1].this.rhs.args[1].expr.powsimp()

    Eq << Eq[-1].this.rhs.args[1].apply(Finset.SumIco.eq.Add_SumIco.of.Lt)

    Eq << 1 - Eq[-1]

    Eq << Eq[-1].this.rhs.apply(Finset.SumIco.eq.Sum_UFnAdd, 1)

    Eq << Eq[-1] / (x * 2)

    Eq << Eq[-1] + Eq.negative_sqrt

    Eq << Eq[-1].this.find(Mul).apply(Nat.Mul.distribute)

    Eq << Eq[-1].this.find(Mul).apply(Rat.Div.cancel, 2)

    Eq << Eq[-1].this.find(Binomial).apply(Finset.Binom.eq.Div.Binom.decrease)

    Eq << Eq[-1].this.find(Binomial).apply(Finset.Binom.eq.Div.Binom)

    Eq << Eq[-1].this.rhs.apply(Finset.Mul_Sum.eq.Sum_Mul)

    Eq << Eq[-1].this.rhs.expr.ratsimp()

    Eq << Bool.Eq.Eq.Eq.apply(Eq[-1], Eq.g_definition)

    Eq << Real.Eq.series.Infty.of.Eq.coefficient.apply(Eq[-1].reversed, x=x)


if __name__ == '__main__':
    run()

# created on 2020-10-21
# updated on 2026-08-22
