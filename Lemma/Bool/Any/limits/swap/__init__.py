from util import *


@apply
def apply(self, i=0, j=1):
    from Lemma.Fin.Sum_BFn.comm import rewrite
    return rewrite(Any, self, i, j)


@prove
def prove(Eq):
    from Lemma import Bool, Set

    a, b, c, d = Symbol(real=True, positive=True)
    x, y = Symbol(real=True)
    f, g = Function(bool=True)
    Eq << apply(Any[x:a:b, y:c:d](f(x) & g(x, y)))

    Eq << Bool.Iff.given.Imp.Imp.apply(Eq[0])

    Eq << Eq[-2].this.lhs.apply(Set.Any_And.Any_And_Any, simplify=None)

    Eq << Eq[-1].this.rhs.apply(Bool.Any.given.Any.limits.swap, simplify=None)



if __name__ == '__main__':
    run()
# created on 2023-07-02


# updated on 2023-11-12

from . import intlimit
from . import subst
