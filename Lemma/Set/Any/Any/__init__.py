from util import *


@apply(given=True)
def apply(self):
    expr, (i, *ab) = self.of(Any)
    from Lemma.Set.All.All.main import negate
    return Any(expr._subs(i, -i), negate(i, *ab))


@prove
def prove(Eq):
    from Lemma import Set, Bool

    i, a, b = Symbol(integer=True)
    f = Function(real=True)
    Eq << apply(Any[i:a:b](f(i) >= 0))

    Eq << Bool.Any_And_And.Any.apply(Eq[0], simplify=False)

    Eq << Bool.Any_UFnNeg.of.Any.apply(Eq[-1])

    Eq << Eq[-1].this.find(Element).apply(Set.Neg.In.Icc.of.In_Icc)


if __name__ == '__main__':
    run()

# created on 2019-02-13


from . import real
from . import exists_mem_icc_of_exists_mem_ico
del given
from . import given
from . import exists_mem_ico_of_exists_mem_ico_c_sub
from . import exists_mem_icc_of_exists_mem_ico_subst
