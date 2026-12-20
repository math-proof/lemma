from util import *


@apply
def apply(all_historic, y=None):
    (xi, xj), (j, S[0], i), (S[i], S[0], n) = all_historic.of(All[Unequal])
    if xi._has(j):
        xi, xj = xj, xi

    assert xi._subs(i, j) == xj
    if y is None:
        y = all_historic.generate_var(**xi.dtype.dict, shape=(oo,))
    return Any[y[:n]:Equal(Cup[i:n]({y[i]}), Cup[i:n]({xi}))](All[j:i, i:n - 1](Unequal(y[i], y[j])) & (y[n - 1] > ReducedMax(y[:n - 1])))


@prove
def prove(Eq):
    from Lemma import Set, Bool, Tensor, Nat, Real

    i, j = Symbol(integer=True)
    n = Symbol(integer=True, positive=True, given=False)
    x, y = Symbol(shape=(oo,), real=True)
    Eq << apply(All[j:i, i:n + 1](Unequal(x[i], x[j])), y)

    Eq << Eq[1].this.find(Greater).reversed

    Eq << Eq[-1].this.find(ReducedMax).apply(Tensor.ReducedMax.eq.Maxima, i)

    Eq << Eq[-1].this.find(Less).apply(Real.LtMaxima.given.All.Lt)

    Eq << Eq[-1].this.find(Less).reversed

    k = Symbol(ReducedArgMax(x[:n + 1]))
    Eq.k_def = k.this.definition

    Eq << Bool.Any_UFn.given.UFnUFn.apply(Eq[-1], y[:n + 1], Stack[i:n + 1](Piecewise((x[i], i < k), (x[i + 1], i < n), (x[k], True))))

    Eq.eq, Eq.all_gt, Eq.all_ne = Bool.And_And.given.And.Cond.apply(Eq[-1], None)

    Eq << Eq.eq.this.find(Piecewise).apply(Bool.Ite__Ite.eq.IteAnd_Not__Ite, 1)

    Eq << Eq[-1].this.lhs.apply(Set.Cup.eq.UnionCupS, cond={n})

    Eq << Eq[-1].this.lhs.find(Cup)().find(GreaterEqual).simplify()

    Eq << Eq[-1].this.lhs.find(Cup).expr.apply(Set.Finset.eq.Ite)

    Eq << Eq[-1].this.lhs.args[1].apply(Set.CupIco.eq.Cup_UFnAdd, -1)

    Eq << Eq.all_gt.this.expr.apply(Nat.Gt.given.And)

    Eq.all_ne_piece, Eq.all_ge = Bool.All_And.All.All.given.apply(Eq[-1])

    Eq << Bool.Imp.All_Imp.apply(Eq.all_ne_piece)

    Eq << Eq[-1].this.rhs.apply(Bool.BFn_Ite.given.Imp.Imp)

    Eq << Bool.Imp_And.Imp.Imp.apply(Eq[-1])

    Eq <<= Eq[-2].this.apply(Bool.Imp_Imp.Is.ImpAnd), Eq[-1].this.apply(Bool.Imp_Imp.Is.ImpAnd)

    Eq <<= Eq[-2].this.lhs.apply(Set.In.Ico.Inter.of.Lt.In_Ico), Eq[-1].this.lhs.apply(Set.In.Ico.Inter.of.Ge.In_Ico)

    Eq <<= Bool.Imp.All_Imp.implicit_x.apply(Eq[-2]), Bool.Imp.All_Imp.implicit_x.apply(Eq[-1])

    Eq << Eq[-1].limits_subs(i, i - 1)

    Eq << Bool.Cond.of.All.subst.apply(Eq[0], i, k)

    Eq << Eq[0].this.apply(Bool.All.limits.swap.intlimit)

    Eq << Bool.Cond.of.All.subst.apply(Eq[-1], j, k)

    Eq << Eq[-1].this.expr.reversed

    Eq << Bool.Imp.All_Imp.apply(Eq.all_ge)

    Eq << Eq[-1].this.rhs.apply(Bool.BFn_Ite.given.Imp.Imp)

    Eq << Bool.Imp_And.Imp.Imp.apply(Eq[-1])

    Eq <<= Eq[-2].this.apply(Bool.Imp_Imp.Is.ImpAnd), Eq[-1].this.apply(Bool.Imp_Imp.Is.ImpAnd)

    Eq <<= Eq[-2].this.lhs.apply(Set.In.Ico.Inter.of.Lt.In_Ico), Eq[-1].this.lhs.apply(Set.In.Ico.Inter.of.Ge.In_Ico)

    Eq <<= Bool.Imp.All_Imp.implicit_x.apply(Eq[-2]), Bool.Imp.All_Imp.implicit_x.apply(Eq[-1])

    Eq << Eq[-1].limits_subs(i, i - 1)

    Eq << Tensor.All.Ge.of.Eq_ReducedArgMax.apply(Eq.k_def)

    Eq << Set.All.Is.AllInter.AllSDiff.split.apply(Eq[-1], cond=i < k)

    Eq << Set.AllSDiff.of.All.apply(Eq[-1], Range(k + 1, n + 1))

    Eq << Bool.Imp.All_Imp.apply(Eq.all_ne)

    Eq << Eq[-1].this.rhs.apply(Bool.BFn_Ite.given.Imp.Imp)

    Eq << Bool.Imp_And.Imp.Imp.apply(Eq[-1])

    Eq <<= Eq[-2].this.apply(Bool.Imp_Imp.Is.ImpAnd), Eq[-1].this.apply(Bool.Imp_Imp.Is.ImpAnd)

    Eq <<= Eq[-2].this.lhs.args[::2].apply(Set.In.Ico.Inter.of.Lt.In_Ico), Eq[-1].this.lhs.args[::2].apply(Set.In.Ico.Inter.of.Ge.In_Ico)

    Eq <<= Eq[-2].this.rhs.apply(Bool.BFn_Ite.given.Imp.Imp), Eq[-1].this.rhs.apply(Bool.BFn_Ite.given.Imp.Imp)

    Eq <<= Bool.Imp_And.Imp.Imp.apply(Eq[-2]), Bool.Imp_And.Imp.Imp.apply(Eq[-1])

    Eq <<= Eq[-4].this.apply(Bool.Imp_Imp.Is.ImpAnd), Eq[-3].this.apply(Bool.Imp_Imp.Is.ImpAnd), Eq[-2].this.apply(Bool.Imp_Imp.Is.ImpAnd), Eq[-1].this.apply(Bool.Imp_Imp.Is.ImpAnd)

    Eq << Eq[-2].this.find(Element[2]).apply(Set.Gt.of.In_Ico.domain)

    Eq <<= Eq[-4].this.lhs.args[:2].apply(Set.In.Ico.Inter.of.Lt.In_Ico), \
        Eq[-3].this.lhs.args[:2].apply(Set.In.Ico.Inter.of.Ge.In_Ico),\
        Eq[-1].this.lhs.args[:2].apply(Set.In.Ico.Inter.of.Ge.In_Ico)

    Eq <<= Eq[-3].this.apply(Bool.Imp.fold, 0),\
        Eq[-2].this.apply(Bool.Imp.fold, 0),\
        Eq[-1].this.apply(Bool.Imp.fold, 0)

    Eq <<= Bool.Imp.All_Imp.implicit_x.apply(Eq[-3]), \
        Bool.Imp.All_Imp.implicit_x.apply(Eq[-2]), \
        Bool.Imp.All_Imp.implicit_x.apply(Eq[-1])

    Eq <<= Eq[-3].this.expr.apply(Bool.Imp.All_Imp.implicit_x), \
        Eq[-2].this.expr.apply(Bool.Imp.All_Imp.implicit_x), \
        Eq[-1].this.expr.apply(Bool.Imp.All_Imp.implicit_x)

    Eq <<= Set.All.given.AllUnion.apply(Eq[-3], (j, 0, i)),\
        Eq[-2].limits_subs(i, i - 1),\
        Eq[-1].limits_subs(i, i - 1).limits_subs(j, j - 1)

    Eq << Set.All.given.AllUnion.apply(Eq[-3], (i, 0, n + 1))

    Eq <<= Set.All.given.AllUnion.apply(Eq[-2], (j, 0, i)), Set.All.given.AllUnion.apply(Eq[-1], (j, 0, i))

    Eq <<= Set.All.given.AllUnion.apply(Eq[-1], (i, 0, n + 1))




if __name__ == '__main__':
    run()
# created on 2023-11-12
