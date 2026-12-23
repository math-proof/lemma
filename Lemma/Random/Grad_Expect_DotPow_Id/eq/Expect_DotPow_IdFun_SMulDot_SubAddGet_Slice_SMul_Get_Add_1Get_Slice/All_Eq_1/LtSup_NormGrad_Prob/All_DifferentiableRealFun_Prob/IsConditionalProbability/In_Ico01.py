from util import *


@apply(given=True)
def apply(eq, lt):
    ((r, t), (((a, (S[0], S[t])), S[a[:t].bvar]), ((s, (S[0], S[t])), S[s[:t].bvar]))), S[r[t]] = eq.of(Equal[Conditioned[Indexed, Equal[Sliced] & Equal[Sliced]]])
    assert a.is_random and s.is_random and r.is_random

    ((γ, (S[t], [S[t]])), (((S[r[t:]], S[s[t].as_boolean()]), (S[r[t:]],), (S[a], π)), [S[π], S[1]])), [S[s[t].bvar]], [S[t]] = lt.of(Sup[Abs[Pow[Stack] @ Derivative[Expectation[Conditioned]]]] < Infinity)
    return Equal(γ ** Stack[t](t) @ Derivative[π](Expectation[r, a:π](r)),
                 γ ** Stack[t](t) @ Stack[t](Expectation[r, a:π, s](Derivative[π](log(Pr[a:π](a[t].random_argument | s[t].random_argument))) * (γ ** Stack[t](t) @ r[t:]))))


@prove
def prove(Eq):
    from Lemma import Real, Tensor, Random, Bool, Vector

    b, D = Symbol(integer=True, positive=True)
    s = Symbol(shape=(oo, b), real=True, random=True) # states / observation

    a = Symbol(shape=(oo,), integer=True, random=True) # actions
    r = Symbol(shape=(oo,), real=True, random=True) # rewards
    π = Symbol(shape=(D,), real=True) # trainable weights for the agent
    t = Symbol(integer=True) # time step counter
    γ = Symbol(domain=Interval(0, 1, right_open=True)) # Discount factor: penalty to uncertainty of future rewards; myopic for γ = 0; and far-sighted for γ = 1
    *Eq[-2:], Eq.hypothesis = apply(
                Equal(r[t] | s[:t] & a[:t], r[t]), # history-irrelevant conditional independence assumption for rewards based on states and actions
                Less(Sup[s[t].bvar, t](Abs(γ ** Stack[t](t) @ Derivative[π](Expectation[r[t:], a:π](r[t:] | s[t])))), oo))

    @Function(real=True, shape=())# Action-Value Function
    def Q(st, at, *limits):
        [π], [γ] = limits
        s_var, t = st.of(Indexed)
        a_var, S[t] = at.of(Indexed)
        assert s[t] != st and a[t] != at
        return γ ** Stack[t](t) @ Expectation[r[t:], a:π](r[t:] | Equal(s[t], st) & Equal(a[t], at))
    Eq.Q_Function = (Q[π] ^ γ)(s[t].bvar, a[t].bvar).this.defun()

    @Function(real=True, shape=())# State-Value Function
    def V(st, *limits):
        [π], [γ] = limits
        s_var, t = st.of(Indexed)
        assert s[t] != st
        return γ ** Stack[t](t) @ Expectation[r[t:], a:π](r[t:] | Equal(s[t], st))
    Eq.V_Function = (V[π] ^ γ)(s[t].bvar).this.defun()

    Eq << Eq[1].this.find(MatMul).apply(Real.Dot.Grad.eq.Grad.Dot)

    Eq << Eq[-1].subs(Eq.V_Function.reversed)

    Eq << Random.GradExpectDotPow_Id.eq.ExpectDotFunSMul_GradLogProbCond.of.GtInftySup.All_Differentiable_Prob.All_Integrable.All_LeNormGrad.All_Eq_ExpectCondDot.All_Eq_ExpectCondDot.All_Eq_Joint.All_EqWithDensity.In_Ico.apply(Eq[0], Eq.Q_Function, Eq.V_Function, Eq[-1])

    Eq << Eq[-1].this.rhs.apply(Tensor.Dot.eq.Sum_MulGetS)

    Eq << Eq[-1].this.find(Mul[Expectation]).apply(Random.Mul_Expect.eq.ExpectMul)

    Eq.eq_expect = Eq[-1].this.rhs.apply(Random.Sum_Expect.eq.ExpectSum)

    Eq << Random.ExpectSMul_GradLogProbCond.eq.ExpectSMulExpectCondDotPow_Id.of.All_LeNorm.StronglyMeasurable.All_Eq.All_EqWithDensity.In_Ico.apply(Eq[0], γ, t, π)

    Eq << Eq.Q_Function.subs(s[t].bvar, s[t]).subs(a[t].bvar, a[t])

    Eq << Eq[-2].subs(Eq[-1].reversed)

    Eq << Eq[-1] * γ ** t

    Eq << Eq[-1].this.lhs.apply(Random.Mul_Expect.eq.ExpectMul)

    Eq << Eq[-1].this.rhs.apply(Random.Mul_Expect.eq.ExpectMul)

    Eq << Vector.Sum.All_Eq.apply(Eq[-1], (t, 0, oo))

    Eq << Eq[-1].this.rhs.apply(Random.Sum_Expect.eq.ExpectSum)

    Eq << Eq[-1].this.lhs.apply(Random.Sum_Expect.eq.ExpectSum)

    Eq << Bool.Eq.Eq.Eq.apply(Eq.eq_expect, Eq[-1])

    Eq << Eq[-1].this.find(Sum).apply(Tensor.Sum.eq.Dot, 1)

    Eq << Eq[-1].this.rhs.apply(Random.ExpectDot.eq.Dot_Expect)

    Eq << Eq[-1].this.rhs.find(Stack).apply(Tensor.Stack_PowGetS.eq.Pow)

    Eq << Eq[-1].this.rhs.find(Expectation).apply(Random.ExpectStack.eq.Stack_Expect)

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
# created on 2023-04-07
# updated on 2023-04-14
