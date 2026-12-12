from util import *


@apply(given=True)
def apply(eq):
    ((r, t), (((s, (S[0], S[t])), S[s[:t].bvar]), ((a, (S[0], S[t])), S[a[:t].bvar]))), S[r[t]] = eq.of(Equal[Conditioned[Indexed, Equal[Sliced] & Equal[Sliced]]])
    assert s.is_random and r.is_random and a.is_random

    return Equal(r[t:] | s[:t + 1] & a[:t + 1], r[t:] | s[t] & a[t])


@prove
def prove(Eq):
    from Lemma import Random, Rat, Tensor

    b = Symbol(integer=True, positive=True)
    s = Symbol(shape=(oo, b), real=True, random=True) # states
    r = Symbol(shape=(oo,), real=True, random=True) # rewards
    a = Symbol(shape=(oo,), integer=True, random=True) # actions
    t = Symbol(integer=True, positive=True) # time counter
    Eq << apply(
        Equal(r[t] | s[:t] & a[:t], r[t])) # history-irrelevant conditional independence assumption

    Eq << Random.Indep.Indep_Joint.apply(Eq[0], 0)

    Eq << Random.All_IndepJointSFun.All_Indep_Fun.All_Measurable.All_Measurable.infty.apply(Eq[-1])

    Eq << Random.Indep.Indep_Joint.apply(Eq[0], 1)

    Eq << Random.All_IndepJointSFun.All_Indep_Fun.All_Measurable.All_Measurable.infty.apply(Eq[-1])

    Eq << Rat.Ne_0.of.Div1.gt.Zero.apply(Eq[0])

    Eq << Random.Indep_Joint.Indep.CondIndep.Measurable.Measurable.Measurable.apply(Eq[-1], Eq[-2], Eq[-4])

    Eq << Eq[-2].subs(t, t + 1)

    Eq << Eq[-1].this.find(Equal).apply(Tensor.Eq.Is.GetSlice.Get)

    Eq << Eq[-1].this.find(Equal[3]).apply(Tensor.Eq.Is.GetSlice.Get)

    Eq << Random.All_All_All_FunctionNe_0EqProbS_Cond.CondIndepFunComap_InferInstanceComapLeHz.SinglePSpacePi.Measurable.Measurable.Measurable.apply(Eq[-1], Eq[-4])

    Eq << Eq[-1].this.find(And).args[::2].apply(Tensor.Stack.UFn.Is.Stack)

    Eq << Eq[-1].this.find(And).args[::2].apply(Tensor.Stack.UFn.Is.Stack)





if __name__ == '__main__':
    run()
# created on 2023-04-02
# updated on 2023-05-20
