from util import *


@apply
def apply(imply):
    ou, *limits = imply.of(Any[Or])

    return Or(*(Any(eq, *limits) for eq in ou))


@prove
def prove(Eq):
    from Lemma import Bool, Set
    x = Symbol(real=True)
    A = Symbol(etype=dtype.real)

    f, g = Function(integer=True)

    Eq << apply(Any[x:A]((g(x) > 0) | (f(x) > 0)))

    Eq << Bool.Imp.et.Imp.Iff.apply(Eq[0])

    Eq << Eq[-2].this.lhs.apply(Bool.OrAnyS.of.Any_Or)

    Eq << Eq[-1].this.rhs.apply(Set.Any_Or.Or_Any.exists_mem_or_of_exists_or_exists)


if __name__ == '__main__':
    run()

# created on 2019-02-28
