from util import *


@apply(given=True)
def apply(given, index=-1):
    eqs = given.of(Unequal[Pr[And], 0])

    if eqs[-1].is_Tuple:
        eqs, *weights = eqs
    else:
        weights = []

    lhs, rhs = std.array_split(eqs, index)
    lhs = And(*lhs)
    rhs = And(*rhs)
    return Equal(Pr(lhs, *weights, given=rhs), Pr(rhs, *weights, given=lhs) * Pr(lhs, *weights) / Pr(rhs, *weights))


@prove
def prove(Eq):
    from Lemma import Random, Nat

    x, y = Symbol(real=True, random=True)
    Eq << apply(Unequal(Pr(x, y), 0))

    Eq << Random.Have.et.Have.All_NeProb_Joint1_2_0.SinglePSpacePi.apply(Eq[0])

    Eq <<= Random.All_EqProb_Joint.SinglePSpacePi.apply(Eq[-2], y), Random.All_EqProb_Joint.SinglePSpacePi.apply(Eq[-1], x)

    Eq << Nat.Eq_Div.of.Eq.Ne_0.apply(Eq[-1], Eq[-3]).reversed

    Eq << Eq[-1].subs(Eq[-3])




if __name__ == '__main__':
    run()
# created on 2024-06-18
# updated on 2024-06-20
