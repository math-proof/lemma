from util import *


@apply(given=True)
def apply(Q_def):
    (γ, (discount, ((limit_rt, et), (S[limit_rt],), *weights))), Q_st_var = Q_def.of(Equal[(1 - Symbol) * MatMul[Expectation[Conditioned]]])
    r, (t, S[oo]) = limit_rt.of(Sliced)
    ((a, S[t]), S[a[t].bvar]), ((s, S[t]), S[s[t].bvar]) = et.of(Equal[Indexed] & Equal[Indexed])
    S[γ], (k, [S[k]]) = discount.of(Pow[Stack])

    assert a.is_random and s.is_random and r.is_random
    S[s[t].bvar], S[a[t].bvar], *S[weights], [S[γ]] = Q_st_var.of(Function)

    return Equal((1 - γ) * discount @ Expectation(r[t:] | s[t]), Expectation(Q_st_var._subs(a[t].bvar, a[t]) | s[t]))


@prove
def prove(Eq):
    from Lemma import Random, Real, Bool, Rat

    b = Symbol(integer=True, positive=True)
    s = Symbol(shape=(oo, b), real=True, random=True) # states / observation
    a = Symbol(shape=(oo,), integer=True, random=True) # actions
    r = Symbol(shape=(oo,), real=True, random=True) # rewards
    t, k = Symbol(integer=True) # time countor
    Q = Function(real=True, shape=()) # Action-Value Function
    γ = Symbol(domain=Interval(0, 1, left_open=True)) # Discount factor: penalty to uncertainty of future rewards; myopic for γ = 0; and far-sighted for γ = 1
    Eq << apply(Equal((Q ^ γ)(s[t].bvar, a[t].bvar), (1 - γ) * γ ** Stack[k](k) @ Expectation(r[t:] | s[t] & a[t])))

    Eq << Rat.Ne_0.of.Div1.gt.Zero.apply(Eq[0])

    Eq << Random.All_NeProb_0.of.All_Ne0ProbJoint.apply(Eq[-1], 0)

    Eq << Eq[1].this.rhs.apply(Random.Expect.eq.Sum_Mul_Prob)

    Eq << Eq[-1].subs(Eq[0])

    Eq << Bool.And_And.given.And.Cond.apply(Eq[-1])

    Eq << Eq[-1].this.rhs.find(Expectation).apply(Random.All_Eq_Integral_SMulProb_Cond.Measurable.SinglePSpacePi)

    Eq << Eq[-1].this.find(Pow @ Integral).apply(Real.Dot.eq.Integral)

    Eq << Eq[-1].this.find(Mul[Integral]).apply(Real.Mul_Integral.eq.Integral_Mul)

    Eq << Eq[-1].this.find(Pr[2]).apply(Random.ProbCond_Joint.eq.DivProbSCond)

    Eq << Eq[-1].this.rhs.find(Sum).apply(Real.Sum.eq.Integral)

    Eq << Eq[-1].this.find(Sum[Pr]).apply(Random.Sum.eq.Prob)

    Eq << Eq[-1].this.find(Expectation).apply(Random.All_Eq_Integral_SMulProb_Cond.Measurable.SinglePSpacePi)

    Eq << Eq[-1].this.lhs.find(MatMul).apply(Real.Dot.eq.Integral)





if __name__ == '__main__':
    run()
# created on 2023-04-12
# updated on 2023-10-14
