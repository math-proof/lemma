from util import *


@apply(given=True)
def apply(eq, i, swap=False):
    ((r, t), ((s, (S[0], S[t])), S[s[:t].bvar])), S[r[t]] = eq.of(Equal[Conditioned[Indexed, Equal[Sliced]]])
    # assert t >= 0
    assert s.is_random and r.is_random
    if swap:
        s, r = r, s
    return Imply(t > i, Equal(Covariance(r[t], s[i]), Zeros(*r[t].shape).outer_product(Zeros(*s[i].shape))))


@prove
def prove(Eq):
    from Lemma import Random, Bool, Nat

    s, r = Symbol(shape=(oo,), real=True, random=True)
    t, i = Symbol(integer=True) # time counter
    Eq << apply(
        Equal(r[t] | s[:t], r[t]), i) # history-irrelevant conditional independence assumption

    Eq << Random.All_EqGetPiCond.All_Ne_0.All_Eq_Mul.All_MeasurableSet.apply(Eq[0], i)

    Eq << Eq[-1].this.expr.apply(Random.Eqℂ𝕠𝕧Pi.Integrable_Pi.Integrable_Pi.IndepFun, swap=True)

    Eq << Bool.Imp.All_Imp.implicit_x.apply(Eq[1], i)

    Eq << Nat.All.All.domain_defined.apply(Eq[-1])




if __name__ == '__main__':
    run()
# created on 2023-04-19
