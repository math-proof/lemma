from util import *


@apply(given=True)
def apply(eq, Q_def, V_def, A_def, lt, π_quote=None):
    from Lemma.Random.FunctionNe_0Eq_Expect_Cond.et.FunctionNe_0Eq_Expect_CondAdd_Eq.et.MEq_Expect_CondAdd.All_Eq_Expect_CondDotPow_Get_Slice_Eq.All_Eq_Expect_CondDotPow_Get_Slice.CondIndepGet_SliceAdd_Joint.All_Measurable.LtGet_Abs_Infty.All_Measurable.In_Ico1 import extract_QVA
    s, a, r, [π], γ, t, Q_st_var, V_st_var, A_st_var = extract_QVA(eq, Q_def, V_def, A_def, lt)
    assert π_quote.shape == π.shape
    return Equal(γ ** Stack[t](t) @ Derivative[π](Expectation[r, a:π](r)),
                 γ ** Stack[t](t) @ Stack[t](Expectation[a:π_quote, s](Derivative[π](Pr[a:π](a[t].random_argument | s[t].random_argument)) / Pr[a:π_quote](a[t].random_argument | s[t].random_argument) * A_st_var._subs(s[t].bvar, s[t])._subs(a[t].bvar, a[t]))))


@prove
def prove(Eq):
    from Lemma import Random

    b, D = Symbol(integer=True, positive=True)
    s = Symbol(shape=(oo, b), real=True, random=True) # states / observation

    a = Symbol(shape=(oo,), integer=True, random=True) # actions
    r = Symbol(shape=(oo,), real=True, random=True) # rewards
    π, π_quote = Symbol(shape=(D,), real=True) # trainable weights for the agent
    t = Symbol(integer=True) # time step counter
    V, Q, A = Function(real=True, shape=()) # State-Value, Action-Value, Advantage Function
    γ = Symbol(domain=Interval(0, 1, right_open=True)) # Discount factor: penalty to uncertainty of future rewards; myopic for γ = 0; and far-sighted for γ = 1
    *Eq[-5:], Eq.hypothesis = apply(
                Equal(r[t] | s[:t] & a[:t], r[t]), # history-irrelevant conditional independence assumption for rewards based on states and actions
                Equal((Q[π] ^ γ)(s[t].bvar, a[t].bvar), γ ** Stack[t](t) @ Expectation[r[t:], a:π](r[t:] | s[t] & a[t])),
                Equal((V[π] ^ γ)(s[t].bvar), γ ** Stack[t](t) @ Expectation[r[t:], a:π](r[t:] | s[t])),
                Equal((A[π] ^ γ)(s[t].bvar, a[t].bvar), (Q[π] ^ γ)(s[t].bvar, a[t].bvar) - (V[π] ^ γ)(s[t].bvar)),
                Less(Sup[s[t].bvar, t](Abs(Derivative[π]((V[π] ^ γ)(s[t].bvar)))), oo),
                π_quote)

    Eq << Random.Eq.Dot.Grad.Expect.of.Eq_Conditioned.Eq_Expect.Eq_Expect.Eq_Sub.GtInftySup.A_Function.apply(*Eq[:5])

    Eq << Eq[-1].this.rhs.find(Expectation).apply(Random.Expect_Cond.eq.Expect.of.Integrable.Measurable.joint, s[t])

    Eq << Eq[-1].this.rhs.find(Expectation[~Expectation]).apply(Random.All_FunctionNeMapPi_Brace_0EqExpectS_Cond_Eq.All_Function_EqProb_Joint, π_quote)

    Eq << Eq[-1].this.rhs.find(Derivative).doit()

    Eq << Eq[-1].this.rhs.find(Expectation).apply(Random.Expect_Cond.eq.Expect.of.Integrable.Measurable)

    Eq << Eq.hypothesis.this.rhs.find(Expectation).simplify()

    # https://arxiv.org/pdf/1506.02438.pdf#page=13 (Proof of Proposition 1)




if __name__ == '__main__':
    run()
# created on 2023-04-04
# updated on 2023-04-14
