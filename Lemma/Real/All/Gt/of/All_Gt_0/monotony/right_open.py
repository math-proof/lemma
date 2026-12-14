from util import *


@apply
def apply(given):
    (fx, (x, S[1])), (S[x], domain) = given.of(All[Derivative > 0])
    a, b = domain.of(Interval)
    assert not domain.left_open
    return All[x:Interval(a, b, left_open=True, right_open=domain.right_open)](Greater(fx, fx._subs(x, a)))


@prove
def prove(Eq):
    from Lemma import Real, Set, Bool, Nat

    a, b = Symbol(real=True, given=True)
    domain = Interval(a, b, right_open=True)
    x, t, e = Symbol(real=True)
    f = Function(real=True)
    Eq << apply(All[x:domain](Derivative[x](f(x)) > 0))

    Eq << Bool.Imp.of.Cond.apply(Eq[0], cond=t < b)

    Eq << Bool.Imp_And.of.ImpAnd.apply(Eq[-1])

    Eq << Eq[-1].this.rhs.apply(Bool.All.of.Lt.All.limits.restrict)

    Eq << Eq[-1].this.rhs.apply(Real.All.Gt.of.All_Gt_0.monotony.right_close)

    Eq << Eq[-1].subs(t, b - e)

    Eq << Eq[-1].this.lhs.simplify()

    Eq << -Eq[-1].this.lhs

    Eq.suffice = Eq[-1].this.rhs.apply(Bool.All.limits.subst.Neg.real, x, b - x)

    Eq << ~Eq[1]

    Eq << Eq[-1].this.apply(Bool.Any.limits.subst.Neg.real, x, b - x)

    Eq << Bool.Any.And.of.Any.limits.Cond.apply(Eq[-1], simplify=None)

    Eq << Eq[-1].this.find(Element).apply(Set.Gt.of.In_Icc)

    η = Symbol(real=True, positive=True)
    Eq << Eq[-1].this.find(Greater).apply(Real.Any.Gt.of.Gt_0, var=η)

    Eq << Eq[-1].this.find(And).apply(Bool.Any_And.of.Any.All, simplify=None)

    Eq << Bool.Any.of.Any.limits.swap.apply(Eq[-1], simplify=None)

    Eq << Nat.Any.Any_And.exists_sep_of_and.apply(Eq[-1])

    Eq << Eq.suffice.subs(e, η)

    Eq << Bool.Any_And.Any.All.All_Function.apply(Eq[-1], Eq[-2])





if __name__ == '__main__':
    run()
# created on 2020-04-23
# updated on 2023-05-17
