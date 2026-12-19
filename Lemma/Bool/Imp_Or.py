from util import *



@apply(given=True)
def apply(given, *, cond=None):
    lhs, rhs = given.of(boolalg.Imply)
    return boolalg.Imply(cond | lhs, cond | rhs)


@prove
def prove(Eq):
    from Lemma import Bool

    p, q, r = Symbol(bool=True)
    Eq << apply(boolalg.Imply(p, q), cond=r)

    Eq << Bool.OrNot.ImpNot.apply(Eq[0])

    Eq << Bool.OrNot.apply(Eq[1])

    Eq << Bool.Or_And.Is.AndOrS.apply(Eq[-1])

    Eq << Bool.Or.given.Or.apply(Eq[-1], slice(0, 3, 2))





if __name__ == '__main__':
    run()
# created on 2019-10-05
# updated on 2022-01-27
