from util import *


@apply(given=True)
def apply(eq, Q_def, V_def, MDV_def, ge):
    from Lemma.Random.FunctionNe_0Eq_Expect_Cond.et.FunctionNe_0Eq_Expect_CondAdd_Eq.et.MEq_Expect_CondAdd.All_Eq_Expect_CondDotPow_Get_Slice_Eq.All_Eq_Expect_CondDotPow_Get_Slice.CondIndepGet_SliceAdd_Joint.All_Measurable.LtGet_Abs_Infty.All_Measurable.In_Ico1 import extract_QVA
    s, a, r, [π], γ, t, Q_st_var, V_st_var = extract_QVA(eq, Q_def, V_def)
    (((S[Q_st_var._subs(a[t].bvar, a[t])], S[s[t].as_boolean()]), (a, π_quote)), ((S[Pr[a:π_quote](a[t] | s[t])], S[Pr[a:π](a[t] | s[t])]), S[Pr[π, π_quote](s[t])], S[Pr[s:π](s[t])])), MDV_st_var = MDV_def.of(Equal[Expectation[Conditioned] - KL * Expr / Expr])
    S[MDV_st_var], S[MDV_st_var._subs(π_quote, π)] = ge.of(Expr >= Expr)

    return V_st_var._subs(π, π_quote) >= V_st_var, \
        γ ** Stack[t](t) @ Expectation[r, a:π_quote](r) >= γ ** Stack[t](t) @ Expectation[r, a:π](r)


@prove
def prove(Eq):
    from Lemma import Random, Bool, Nat, Rat, Int, Real

    b, D = Symbol(integer=True, positive=True)
    s = Symbol(shape=(oo, b), real=True, random=True) # states / observation
    a = Symbol(shape=(oo,), integer=True, random=True) # actions
    r = Symbol(shape=(oo,), real=True, random=True) # rewards
    t = Symbol(integer=True) # time step counter
    π, π_quote = Symbol(shape=(D,), real=True) # trainable weights for the agent
    V, Q = Function(real=True, shape=()) # State-Value, Action-Value Function
    γ = Symbol(domain=Interval(0, 1, right_open=True)) # Discount factor: penalty to uncertainty of future rewards; myopic for γ = 0; and far-sighted for γ = 1
    MDV = Function(r'\mathcal{M}_\mathfrak{D}V', real=True, shape=())
    *Eq[-5:], (Eq.ge_VF, Eq.ge_reward) = apply(Equal(r[t] | s[:t] & a[:t], r[t]), # history-irrelevant conditional independence assumption for rewards based on states and actions
                Equal((Q[π] ^ γ)(s[t].bvar, a[t].bvar), γ ** Stack[t](t) @ Expectation[r[t:], a:π](r[t:] | s[t] & a[t])),
                Equal((V[π] ^ γ)(s[t].bvar), γ ** Stack[t](t) @ Expectation[r[t:], a:π](r[t:] | s[t])),
                Equal((MDV[π, π_quote] ^ γ)(s[t].bvar), Expectation[a:π_quote]((Q[π] ^ γ)(s[t].bvar, a[t]) | s[t]) - Pr[π, π_quote](s[t]) / Pr[s:π](s[t]) * KL(Pr[a:π_quote](a[t] | s[t]), Pr[a:π](a[t] | s[t]))),
                GreaterEqual((MDV[π, π_quote] ^ γ)(s[t].bvar), (MDV[π, π] ^ γ)(s[t].bvar)))

    Eq << Nat.Ge.given.Ge_0.apply(Eq.ge_VF)

    Eq.VQ, Eq.VV, Eq.QV = Random.FunctionNe_0Eq_Expect_Cond.et.FunctionNe_0Eq_Expect_CondAdd_Eq.et.MEq_Expect_CondAdd.All_Eq_Expect_CondDotPow_Get_Slice_Eq.All_Eq_Expect_CondDotPow_Get_Slice.CondIndepGet_SliceAdd_Joint.All_Measurable.LtGet_Abs_Infty.All_Measurable.In_Ico1.apply(*Eq[:3])

    Eq.Q_quote = Eq[1].subs(π, π_quote)

    Eq.V_quote = Eq[2].subs(π, π_quote)

    Eq.VQ_quote, Eq.VV_quote, Eq.QV_quote = Random.FunctionNe_0Eq_Expect_Cond.et.FunctionNe_0Eq_Expect_CondAdd_Eq.et.MEq_Expect_CondAdd.All_Eq_Expect_CondDotPow_Get_Slice_Eq.All_Eq_Expect_CondDotPow_Get_Slice.CondIndepGet_SliceAdd_Joint.All_Measurable.LtGet_Abs_Infty.All_Measurable.In_Ico1.apply(Eq[0], Eq.Q_quote, Eq.V_quote)

    Eq << Eq[3].subs(π_quote, π)

    Eq << Eq[3] - Eq[-1]

    Eq << Int.Le0Sub.of.Ge.apply(Eq[4])

    Eq << Eq[-1].subs(Eq[-2])

    Eq << Nat.Ge.of.Ge.transport.apply(Eq[-1], lhs=0)

    Eq << Eq.QV.subs(a[t].bvar, a[t])

    Eq << Eq[-2].subs(Eq[-1])

    Eq << Eq[-1].this.find(Expectation).simplify()

    Eq << Eq[-1].this.find(Expectation).apply(Random.Expect.Conditioned.law_of_total_expectation)

    Eq << Eq[-1].this.find(-~Expectation).apply(Random.Expect.Conditioned.law_of_total_expectation)

    Eq.ge = Eq[-1].subs(Eq.VV.reversed)

    Eq << Eq.VV_quote - Eq.ge.find(Expectation)

    Eq << Eq[-1].this.rhs.apply(Random.Add_Expect.eq.Expect_Add.Integrable_MapPi.Integrable_MapPi)

    Eq << Eq[-1].this.rhs.find(Add).apply(Nat.AddMulS.eq.Mul_Add)

    Eq << Eq[-1].this.rhs.apply(Random.ExpectMul.eq.Mul_Expect)

    Eq.ge = Eq.ge + Eq[-1]

    Eq << Random.Expect.ge.Inf.apply(Eq.ge.find(Expectation))

    Eq << GreaterEqual(γ, 0, plausible=True)

    Eq << Nat.GeMul.of.Ge_0.Ge.apply(Eq[-1], Eq[-2])

    Eq << -Eq[-1].reversed

    Eq << Nat.GeAddS.of.Ge.Ge.apply(Eq[-1], Eq.ge)

    Eq << Eq[-1].this.find(Inf).limits_subs(s[t + 1].bvar, s[t].bvar)

    Eq << Real.GeInf.of.Ge.apply(Eq[-1], (s[t].bvar,))

    Eq << Eq[-1].this.lhs.apply(Nat.AddMulS.eq.Mul_Add)

    Eq.gt_zero = Greater(1 - γ, 0, plausible=True)

    Eq.ge = Rat.GeDivS.of.Ge.Gt_0.apply(Eq.gt_zero, Eq[-1])

    Eq <<= Random.KL.ge.Zero.apply(Eq.ge.find(KL)), Random.Prob.ge.Zero.apply(Eq.ge.find(Pr)), Rat.Ne_0.of.Div1.gt.Zero.apply(Eq.ge)

    Eq <<= Int.Le0Mul.of.Ge_0.Ge_0.apply(Eq[-2], Eq[-3]), Rat.Inv.gt.Zero.of.Ne_0.apply(Eq[-1])

    Eq << Nat.GeMulS.of.Ge.Gt_0.apply(Eq[-1], Eq[-2])

    Eq << Bool.All.of.Cond.apply(Eq[-1], s[t].bvar, simplify=None)

    Eq << Real.GeInf.of.All_Ge.apply(Eq[-1])

    Eq << Rat.GeDivS.of.Ge.Gt_0.apply(Eq.gt_zero, Eq[-1])

    Eq << Nat.Ge.of.Ge.Ge.apply(Eq.ge, Eq[-1])

    Eq << Real.All.Ge.of.GeInf.apply(Eq[-1])

    Eq <<= Eq[2].subs(s[t].bvar, s[t]).subs(t, 0), Eq.V_quote.subs(s[t].bvar, s[t]).subs(t, 0)

    Eq <<= Random.Expect.All_Eq.apply(Eq[-2]), Random.Expect.All_Eq.apply(Eq[-1])

    Eq <<= Eq[-2].this.find(MatMul).apply(Random.Dot.eq.Expect), Eq[-1].this.find(MatMul).apply(Random.Dot.eq.Expect)

    Eq <<= Eq[-2].this.rhs.apply(Random.Expect_Cond.eq.Expect.of.Integrable.Measurable), Eq[-1].this.rhs.apply(Random.Expect_Cond.eq.Expect.of.Integrable.Measurable)

    Eq <<= Eq[-2].this.rhs.apply(Random.ExpectDot.eq.Dot_Expect), Eq[-1].this.rhs.apply(Random.ExpectDot.eq.Dot_Expect)

    Eq << Eq.ge_VF.subs(t, 0)

    Eq << Random.GeExpect.of.Ge.apply(Eq[-1], (s[0],))

    Eq << Eq[-1].subs(Eq[-3], Eq[-4])

    # https://arxiv.org/pdf/2201.02373.pdf
    # https://arxiv.org/pdf/2211.11030.pdf
    # https://arxiv.org/pdf/2205.01447.pdf
    # https://arxiv.org/pdf/2210.05639.pdf




if __name__ == '__main__':
    run()
# created on 2023-04-20
# updated on 2023-04-24
