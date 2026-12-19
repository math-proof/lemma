from util import *


@apply
def apply(given):
    lhs, rhs = given.of(Less)

    return Less(exp(lhs), exp(rhs))


@prove
def prove(Eq):
    from Lemma import Bool, Real, Nat, Int

    x, y = Symbol(real=True)
    Eq << apply(Less(x, y))

    t = Symbol(y - x)
    Eq << t.this.definition

    Eq << Nat.Gt_0.of.Lt.apply(Eq[0])

    Eq.gt_zero = Int.Gt_Add_Mul.of.Eq_Add_Mul.Gt.apply(Eq[-2], Eq[-1])

    Eq << Eq[-2] + x

    Eq << Eq[1].subs(Eq[-1].reversed)

    Eq << Eq[-1] / exp(x)

    Eq << Eq[-1].this.rhs.apply(Real.MulExpS.eq.ExpAdd)

    r = Symbol(positive=True)
    Eq << Greater(exp(r), 1, plausible=True)

    Eq << Nat.All.forall_const_of_true.apply(Eq[-1])

    Eq << Bool.Function.All.apply(Eq[-1])

    Eq << Eq[-1].subs(Eq[-1].find(Symbol), t)

    Eq << Bool.Cond.of.Imp.Cond.apply(Eq.gt_zero, Eq[-1])




if __name__ == '__main__':
    run()
# created on 2023-04-16
