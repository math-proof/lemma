from util import *


@apply(given=True)
def apply(given):
    x, y = given.of(Greater)
    return Equal(~x, x)


@prove
def prove(Eq):
    from Lemma import Set, ENNReal

    x, y = Symbol(complex=True)
    Eq << apply(x > y)

    Eq << ENNReal.In_RangeOfReal.Lt.apply(Eq[0], simplify=None)

    Eq << Set.EqConj.of.IsReal.apply(Eq[-1])









if __name__ == '__main__':
    run()
# created on 2023-05-01
# updated on 2023-05-02
