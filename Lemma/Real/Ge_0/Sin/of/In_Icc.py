from util import *


@apply
def apply(contains):
    x, domain = contains.of(Element)
    assert domain in Interval(0, S.Pi)
    return GreaterEqual(sin(x), 0)


@prove
def prove(Eq):
    from Lemma import Set, Bool, Real, Nat

    x = Symbol(real=True)
    Eq << apply(Element(x, Interval(0, S.Pi)))

    Eq << Bool.Cond.given.Imp.ImpNot.apply(Eq[1], cond=Equal(x, 0))

    Eq << Bool.FunctionEq.FunctionEq.apply(Eq[-2])

    Eq << Bool.Cond.given.Imp.ImpNot.apply(Eq[-1], cond=Equal(x, S.Pi))

    Eq << Bool.FunctionEq.FunctionEq.apply(Eq[-2])

    Eq << Eq[-1].this.apply(Bool.Imp_Imp.Is.ImpAnd)

    Eq << Bool.Imp.Cond.apply(Eq[0], cond=Eq[-1].lhs)

    Eq << Bool.Imp_And.ImpAnd.apply(Eq[-1])

    Eq << Eq[-1].this.rhs.args[::2].apply(Set.In_SDiff.of.In.Ne, simplify=None)

    Eq << Eq[-1].this.rhs.apply(Set.In_SDiff.of.In.Ne)

    Eq << Eq[-1].this.rhs.apply(Real.Gt_0.Sin.of.In_Icc)

    Eq << Eq[-1].this.rhs.apply(Nat.Ge.of.Gt)




if __name__ == '__main__':
    run()
# created on 2020-11-20
# updated on 2023-05-14
