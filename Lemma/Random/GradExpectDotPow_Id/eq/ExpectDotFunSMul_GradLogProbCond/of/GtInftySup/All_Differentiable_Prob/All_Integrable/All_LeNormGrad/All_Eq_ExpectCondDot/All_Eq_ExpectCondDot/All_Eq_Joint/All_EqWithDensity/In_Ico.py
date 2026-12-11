from util import *


@apply
def apply(eq, Q_def, V_def, lt):
    from Lemma.Random.FunctionNe_0Eq_Expect_Cond.et.FunctionNe_0Eq_Expect_CondAdd_Eq.et.MEq_Expect_CondAdd.All_Eq_Expect_CondDotPow_Get_Slice_Eq.All_Eq_Expect_CondDotPow_Get_Slice.CondIndepGet_SliceAdd_Joint.All_Measurable.LtGet_Abs_Infty.All_Measurable.In_Ico1 import extract_QVA
    s, a, r, [π], γ, t, Q_st_var, V_st_var = extract_QVA(eq, Q_def, V_def, None, lt)
    return Equal(γ ** Stack[t](t) @ Derivative[π](Expectation[r, a:π](r)),
                 γ ** Stack[t](t) @ Stack[t](Expectation[a:π, s](Derivative[π](log(Pr[a:π](a[t].random_argument | s[t].random_argument))) * Q_st_var._subs(s[t].bvar, s[t])._subs(a[t].bvar, a[t]))))


@prove
def prove(Eq):
    from Lemma import Tensor, Real, Random, Bool, Nat

    b, D = Symbol(integer=True, positive=True)
    s = Symbol(shape=(oo, b), real=True, random=True) # states / observation
    a = Symbol(shape=(oo,), integer=True, random=True) # actions
    r = Symbol(shape=(oo,), real=True, random=True) # rewards
    π = Symbol(shape=(D,), real=True) # trainable weights for the agent
    t = Symbol(integer=True) # time step counter
    V, Q = Function(real=True, shape=()) # State-Value, Action-Value Function
    γ = Symbol(domain=Interval(0, 1, right_open=True)) # Discount factor: penalty to uncertainty of future rewards; myopic for γ = 0; and far-sighted for γ = 1
    *Eq[-4:], Eq.hypothesis = apply(
                Equal(r[t] | s[:t] & a[:t], r[t]), # history-irrelevant conditional independence assumption for rewards based on states and actions
                Equal((Q[π] ^ γ)(s[t].bvar, a[t].bvar), γ ** Stack[t](t) @ Expectation[r[t:], a:π](r[t:] | s[t] & a[t])),
                Equal((V[π] ^ γ)(s[t].bvar), γ ** Stack[t](t) @ Expectation[r[t:], a:π](r[t:] | s[t])),
                Less(Sup[s[t].bvar, t](Abs(Derivative[π]((V[π] ^ γ)(s[t].bvar)))), oo))

    n = Symbol(integer=True, nonnegative=True)
    Eq.expect = Random.GradExpectDotPow_Id.eq.AddExpect_Sum_SMul_GradLogProbCond.of.In_Ico.GtInftySup.All_Integrable.All_LeNormGrad.All_Differentiable_Prob.All_Measurable_Prob.All_Eq_Joint.All_EqWithDensity.apply(*Eq[:3], n)

    Eq << Real.EqLim.of.Eq.apply(Eq.expect, (n, oo))

    Eq.limit = Eq[-1].this.find(Limit).apply(Real.Lim.eq.Add)

    Eq << Random.AbsExpect.le.ExpectAbs.apply(Eq.limit.find(Expectation[Derivative]).subs(n, t))

    Eq << Random.Expect.le.Sup.apply(Eq[-1].rhs)

    Eq.le_sup = Nat.Le.of.Le.Le.apply(Eq[-2], Eq[-1])

    Eq << Real.All_Le_Sup.apply(Eq[3].lhs)

    Eq << Bool.All.of.Cond.apply(Eq[-1], s[t].bvar, simplify=None)

    Eq << Real.LeSup.of.All_Le.apply(Eq[-1])

    Eq << Nat.Le.of.Le.Le.apply(Eq[-1], Eq.le_sup)

    Eq << Bool.All.of.Cond.apply(Eq[-1], t, simplify=None)

    Eq << Real.LeSup.of.All_Le.apply(Eq[-1])

    Eq << Nat.Lt.of.Le.Lt.apply(Eq[3], Eq[-1])

    Eq << Eq[-1].this.lhs.limits_subs(t, n)

    Eq << Less(Abs(γ, evaluate=False), 1, plausible=True)

    Eq << Eq[-1].this.lhs.doit()

    Eq << Real.Eq_0.Lim.of.LtAbs.GtInftySup.apply(Eq[-2], Eq[-1])

    Eq << Eq.limit.subs(Eq[-1])

    Eq << Eq[-1].this.rhs.find(Expectation[Sum]).apply(Random.ExpectSum.eq.Sum_Expect)

    Eq << Eq[-1].this.rhs.apply(Random.Sum_Expect.eq.ExpectSum)

    Eq << Eq[-1].this.find(Sum).apply(Tensor.Sum.eq.Dot, 1)

    Eq << Eq[-1].this.rhs.apply(Random.ExpectDot.eq.Dot_Expect)

    Eq << Eq[-1].this.rhs.find(Expectation).apply(Random.ExpectStack.eq.Stack_Expect)

    Eq << Eq[-1].this.rhs.find(Stack).apply(Tensor.Stack_PowGetS.eq.Pow)

    # https://spinningup.openai.com/en/latest/spinningup/rl_intro.html# bellman-equations
    # http://incompleteideas.net/book/bookdraft2017nov5.pdf (Page 47)
    # https://lilianweng.github.io/posts/2018-04-08-policy-gradient/
    # https://danieltakeshi.github.io/2017/04/02/notes-on-the-generalized-advantage-estimation-paper/
    # https://spinningup.openai.com/en/latest/spinningup/rl_intro.html# id4
    # https://huggingface.co/deep-rl-course/unit4/pg-theorem?fw=pt
    # https://www.52coding.com.cn/tags/Reinforcement-Learning/
    # TRPO
    # https://arxiv.org/pdf/1502.05477.pdf




if __name__ == '__main__':
    run()
# created on 2023-03-30
# updated on 2026-09-06
