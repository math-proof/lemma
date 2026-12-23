from util import *


@apply
def apply(given, M=None):
    lim, a = given.of(Equal)
    expr, (n, *_) = lim.args
    assert n.is_integer
    if M is None:
        M = Symbol(positive=True)
    else:
        assert M.domain == Interval.open(0, oo)
    return Any[M](All[n](abs(expr) <= M))


@prove
def prove(Eq):
    from Lemma import Real, Set, Bool, Nat, Int

    n = Symbol(integer=True)
    x = Symbol(real=True, shape=(oo,), given=True)
    a = Symbol(real=True, given=True)
    Eq << apply(Equal(Limit[n:oo](x[n]), a))

    Eq << Real.All_Any_All_LtAbsSub.of.EqLim.apply(Eq[0])

    ε = Eq[-1].expr.expr.rhs
    Eq << Eq[-1].this.expr.expr.apply(Int.Lt.Abs.Max.of.Lt)

    Eq.lt = Eq[-1].subs(ε, S.Half)

    N = Eq.lt.variable
    a_max = Eq.lt.expr.expr.rhs
    M = Symbol(Max(a_max, Maxima[n:N + 1](abs(x[n]))))
    Eq << M.this.definition

    Eq << LessEqual(a_max, M, plausible=True)

    Eq << Eq[-1].this.rhs.definition

    Eq << Eq.lt.this.expr.expr.apply(Nat.Lt.of.Lt.Le, Eq[-1])

    Eq.less_than = Eq[-1].this.expr.expr.apply(Nat.Le.of.Lt)

    Eq << Real.All_GeMaxima.apply(Maxima[n:N + 1](abs(x[n])))

    Eq << LessEqual(Maxima[n:N + 1](abs(x[n])), M, plausible=True)

    Eq << Eq[-1].this.rhs.definition

    Eq << Eq[-2].this.expr.apply(Nat.Le.of.Ge.Le, Eq[-1])

    Eq.any = Int.Any_All_Le.All_Le.Any_All_Le.apply(Eq.less_than, Eq[-1])

    Eq << Nat.Any.Any.exists_of_exists_apply.apply(Eq[1], Eq[1].variable, M)

    Eq << Eq[-1].this.find(Element).apply(Set.In.given.Gt_0)
    Eq << Eq[-1].this.find(All).apply(Bool.All.limits.domain_defined)

    Eq.is_nonzero = Unequal(M, 0, plausible=True)

    Eq << Eq.is_nonzero.this.lhs.definition

    Eq << ~Eq[-1]

    Eq << Eq[-1].this.expr.apply(Nat.And.Ge.of.Eq_Max, simplify=None)

    Eq << Eq[-1].this.expr.args[0].apply(Nat.Eq_0.of.Le_0, simplify=None)

    Eq << Eq[-1].this.find(Equal[0]).apply(Nat.And.Ge.of.Eq_Max, simplify=None)

    Eq << Eq[-1].this.expr.apply(Bool.And.of.And.delete, index=-1)

    Eq << Eq[-1].this.args[0].apply(Int.Eq_0.of.Abs.le.Zero)

    Eq << Eq[-1].this.args[1].apply(Int.Eq_0.of.Abs.le.Zero)

    Eq << Eq[-1].this.apply(Int.EqSub.of.Eq.Eq)

    Eq << GreaterEqual(M, 0, plausible=True)

    Eq << Nat.Gt.of.Ge.Ne.apply(Eq.is_nonzero, Eq[-1])

    Eq << Bool.Any_And.Any.All.apply(Eq[-1], Eq.any)





if __name__ == '__main__':
    run()

# created on 2020-05-16
# updated on 2023-11-17
