from util import *



@apply(given=True)
def apply(given, *limits):
    limits = [*limits]
    for i, (x, *ab) in enumerate(limits):
        if not ab:
            if x.domain:
                limits[i] = (x, x.domain)
    return All(given, *limits)


@prove
def prove(Eq):
    from Lemma import Bool
    S = Symbol(etype=dtype.real)
    e = Symbol(real=True)
    f = Function(shape=(), integer=True)

    Eq << apply(f(e) > 0, (e, S))

    Eq << Eq[0].apply(Bool.All.et.All.All.forall_split_q_not_q, cond=Element(e, S))

    Eq << Bool.And_And.of.And.apply(Eq[-1])


if __name__ == '__main__':
    run()

# created on 2018-04-10
del Ge
from . import Ge
del Le
from . import Le
del Lt
from . import Lt
from . import all_y
from . import real
from . import push_right_endpoint
from . import main
from . import swap_forall_binders
del given
from . import given
from . import all_y_in_b
