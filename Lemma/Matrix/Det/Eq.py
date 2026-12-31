from util import *


@apply(given=True)
def apply(given, *, simplify=True):
    lhs, rhs = given.of(Equal)
    if simplify:
        lhs = det(lhs)
        rhs = det(rhs)
    else:
        lhs = Determinant(lhs, evaluate=False)
        rhs = Determinant(rhs, evaluate=False)

    return Equal(lhs, rhs)


@prove
def prove(Eq):
    from Lemma import Nat

    n, m = Symbol(integer=True, positive=True, given=True)
    i = Symbol(domain=Range(n))
    f, g = Function(shape=(m, m), integer=True)
    Eq << apply(Equal(f(i), g(i)))

    Eq << Nat.Eq.Eq.UFn.apply(Eq[0], det)




if __name__ == '__main__':
    run()

# created on 2020-02-10
# updated on 2023-03-18
