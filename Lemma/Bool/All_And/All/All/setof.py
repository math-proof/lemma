from util import *
from util.utility import given


@given
def apply(all_a, all_b):
    fn, *limits = all_a.of(All)
    _fn, *S[limits] = all_b.of(All)
    return All(fn & _fn, *limits)


@prove
def prove(Eq):
    from Lemma import Set

    e = Symbol(real=True)
    f, g, h = Function(integer=True)
    Eq << apply(All[e:g(e) > 0](f(e) > 0), All[e:g(e) > 0](h(e) > 0))

    Eq << Set.All_And_All.All_And.apply(Eq[-1])




if __name__ == '__main__':
    run()
# created on 2018-11-30
