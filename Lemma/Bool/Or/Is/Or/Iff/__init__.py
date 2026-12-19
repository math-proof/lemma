from util import *


@apply(given=True)
def apply(self, *, cond=None):
    p, q = self.of(boolalg.Iff)
    return boolalg.Iff(p | cond, q | cond)


@prove
def prove(Eq):
    from Lemma import Bool

    p, q, r = Symbol(bool=True)
    Eq << apply(boolalg.Iff(p, q), cond=r)

    Eq << Bool.Imp.Iff.apply(Eq[0])

    Eq << Bool.Imp_Or.apply(Eq[-1], cond=r)

    Eq << Bool.Imp.Iff.apply(Eq[0], reverse=True)

    Eq << Bool.Imp_Or.apply(Eq[-1], cond=r)

    Eq << Bool.Imp.et.Imp.Iff.apply(Eq[1])




if __name__ == '__main__':
    run()
# created on 2022-01-27
# updated on 2026-08-28
del Iff
from . import Iff
