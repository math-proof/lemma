from util import *


@apply(given=True)
def apply(is_negative, z):
    r = is_negative.of(Expr < 0)
    return Equal(Arg(r * z), Arg(-z))


@prove
def prove(Eq):
    from Lemma import Nat, Real, Set

    z = Symbol(complex=True, given=True)
    r = Symbol(real=True)
    Eq << apply(r < 0, Arg(z))

    Eq << Real.Any.Eq.of.Lt_0.apply(Eq[0])

    Eq <<= Eq[1] & Eq[-1]

    Eq << Eq[-1].this.apply(Set.Any_And.Any, simplify=None)

    Eq << Eq[-1].this.expr.apply(Nat.Eq.UFn.given.Eq.UFn)





if __name__ == '__main__':
    run()
# created on 2020-01-18
# updated on 2023-08-26
