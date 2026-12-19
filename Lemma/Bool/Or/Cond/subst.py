from util import *


@apply(given=True)
def apply(given, old, new):
    from Lemma.Set.Or_NotIn.All import rewrite_as_Or
    assert new not in old.domain
    domain = old.domain_bounded
    assert domain is not None and new not in domain
    assert given._has(old)

    from Lemma.Nat.All.forall_const_of_true import all
    cond = all(given, old)
    old = old.unbounded
    assert old != new
    ou = rewrite_as_Or(cond)

    return ou._subs(old, new)


@prove
def prove(Eq):
    from Lemma import Set, Nat

    n = Symbol(integer=True, positive=True)
    x, j = Symbol(integer=True)
    y = Symbol(integer=True, shape=(oo,))
    t = Symbol(domain=Range(n + 1))
    f, g = Function(integer=True)
    Eq << apply(f(x, t) > g(t), t, y[j])

    Eq << Nat.All.forall_const_of_true.apply(Eq[0], t)

    t = Eq[-1].variable
    Eq << Set.Or_NotIn.All.OfImp.apply(Eq[-1], t, y[j])


if __name__ == '__main__':
    run()

# created on 2019-03-19
