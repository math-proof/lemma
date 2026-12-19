from util import *


@apply
def apply(all_contains):
    ((fx, (x, S[1])), R), (S[x], *domain) = all_contains.of(All[Element[Derivative]])
    if len(domain) == 2:
        domain = Interval(*domain)
    else:
        domain, = domain

    assert R in Interval(-oo, oo)
    a, b = domain.of(Interval)
    assert domain.is_closed
    from Lemma.Real.All.Any.Eq.of.All_Eq.intermediate_value_theorem import is_continuous
    f = lambda t: fx._subs(x, t)
    return is_continuous(f, a, b, x=x)


@prove
def prove(Eq):
    from Lemma import Real, Bool, Nat

    a, b, x = Symbol(real=True)
    f = Function(real=True)
    from Lemma.Real.Any.Eq.Rolle.of.Lt.IsContinuous.IsDifferentiable.Eq import is_differentiable
    Eq << apply(is_differentiable(f, a, b, open=False))

    xi = Symbol(domain=Interval(a, b))
    Eq << Element(Subs[x:xi](Eq[0].expr.lhs), Eq[0].expr.rhs, plausible=True)

    Eq << Eq[-1].this.lhs.simplify()

    Eq << Bool.Cond.given.All.apply(Eq[-1], xi)

    Eq << Eq[-2].this.lhs.apply(Real.Deriv.eq.LimDivSubSubX.of.DifferentiableAt)

    Eq << Element(Limit[x:xi](x - xi), Reals, plausible=True)

    Eq << Eq[-1].this.lhs.simplify()

    Eq << Real.EqMul.of.IsLimited.IsLimited.algebraic_limit_theorem.apply(Eq[-1], Eq[-2])

    Eq << Eq[-1].this.rhs.args[1].simplify()

    Eq << Eq[-1].this.lhs.simplify().reversed

    Eq << Nat.All.forall_const_of_true.apply(Eq[-1], xi)


if __name__ == '__main__':
    run()

# created on 2020-04-18
