from util import *


@apply(given=True)
def apply(given):
    x = given.of(Equal[Conjugate, 0])
    assert not x.is_set
    return Equal(x, 0)


@prove
def prove(Eq):
    from Lemma import Complex

    x = Symbol(complex=True, given=True)
    Eq << apply(Equal(~x, 0))

    Eq << Complex.Conj.Eq.apply(Eq[0])


if __name__ == '__main__':
    run()
# created on 2023-05-02
