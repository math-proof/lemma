from util import *


@apply
def apply(gt_zero, given):
    n = gt_zero.of(Expr > 0)
    x = given.of(Expr > 0)
    return Greater(x ** n, 0)


@prove
def prove(Eq):
    from Lemma import Bool, Nat

    x = Symbol(real=True)
    n = Symbol(integer=True)
    Eq << apply(n > 0, x > 0)

    m = Symbol(integer=True, positive=True)
    Eq << Nat.GtPowS.of.Gt.Ge_0.Gt_0.apply(Eq[1], m)

    Eq << Nat.All.forall_const_of_true.apply(Eq[-1], m)

    Eq << Bool.Function.All.apply(Eq[-1])

    Eq << Eq[-1].subs(Eq[-2].variable, n)

    Eq << Nat.Ge_Add_1.of.Gt.apply(Eq[0])

    Eq << Bool.Cond.of.Imp.Cond.apply(Eq[-1], Eq[-2])


if __name__ == '__main__':
    run()
# created on 2023-04-15
