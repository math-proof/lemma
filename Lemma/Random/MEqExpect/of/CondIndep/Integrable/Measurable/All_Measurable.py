from util import *


@apply
def apply(eq):
    ((r, t), ((s, (S[0], S[t])), S[s[:t].bvar])), S[r[t]] = eq.of(Equal[Conditioned[Indexed, Equal[Sliced]]])
    assert s.is_random and r.is_random
    assert t > 0
    return Equal(r[t:] | s[:t + 1], r[t:] | s[t])


@prove
def prove(Eq):
    from Lemma import Random, Rat, Tensor

    b = Symbol(integer=True, positive=True)
    s = Symbol(shape=(oo, b), real=True, random=True) # states / observation
    r = Symbol(shape=(oo,), real=True, random=True) # rewards
    t = Symbol(integer=True, positive=True) # time counter
    Eq << apply(
        Equal(r[t] | s[:t], r[t])) # history-irrelevant conditional independence assumption

    Eq << Random.All_IndepJointSFun.All_Indep_Fun.All_Measurable.All_Measurable.infty.apply(Eq[0])

    Eq << Rat.Ne_0.of.Div1.gt.Zero.apply(Eq[0])

    Eq << Eq[-1].subs(t, t + 1)

    Eq << Eq[-1].this.find(Equal).apply(Tensor.Eq.Is.GetSlice.Get)

    Eq << Random.All_All_All_FunctionNe_0EqProbS_Cond.CondIndepFunComap_InferInstanceComapLeHz.SinglePSpacePi.Measurable.Measurable.Measurable.apply(Eq[-1], Eq[2])

    Eq << Eq[-1].this.find(Equal & Equal).apply(Tensor.Stack.UFn.Is.Stack)




if __name__ == '__main__':
    run()
# created on 2023-04-05
