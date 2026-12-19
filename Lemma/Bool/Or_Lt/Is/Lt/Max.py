from util import *


@apply
def apply(given):
    (x, a), (S[x], b) = given.of(Less | Less)
    return Less(x, Max(a, b))


@prove
def prove(Eq):
    from Lemma import Bool, Nat

    x, a, b = Symbol(real=True, given=True)
    Eq << apply(Less(x, a) | Less(x, b))

    Eq << Bool.Imp.et.Imp.Iff.apply(Eq[0])

    Eq << Eq[-1].this.lhs.apply(Bool.Lt.ou.Lt.Lt_Max)

    Eq << Eq[-2].this.rhs.apply(Nat.Lt_Max.given.Or.Lt)


if __name__ == '__main__':
    run()
# created on 2022-01-02
