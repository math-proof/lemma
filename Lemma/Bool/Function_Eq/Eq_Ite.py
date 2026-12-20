from util import *


@apply(given=True)
def apply(self, index=0):
    from Lemma.Bool.Cond_Ite.Is.And.Imp import piecewise_to_et
    return piecewise_to_et(self, True)[index]



@prove
def prove(Eq):
    from Lemma import Bool

    x, p = Symbol(real=True, shape=())
    A, B = Symbol(etype=dtype.real)
    f, g, h = Function(shape=(), real=True)
    Eq << apply(Equal(p, Piecewise((f(x), Element(x, A)), (g(x), Element(x, B)), (h(x), True))))

    Eq << Bool.Imp_Eq.et.ImpAndNot.et.ImpAndNotS_Eq.Eq_Ite.apply(Eq[0])




if __name__ == '__main__':
    run()
# created on 2023-06-06
