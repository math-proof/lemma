from util import *

# P is condition set;


@apply
def apply(y, x=None):
    U = y.universalSet

    if x is None:
        x = y.generate_var(**y.type.dict)
    return All[x:U - y.set](Unequal(x, y))


@prove
def prove(Eq):
    from Lemma import Set
    y = Symbol(complex=True)
    Eq << apply(y)

    Eq << Set.All.All_Or_NotIn.apply(Eq[0])

if __name__ == '__main__':
    run()

# created on 2021-04-21
