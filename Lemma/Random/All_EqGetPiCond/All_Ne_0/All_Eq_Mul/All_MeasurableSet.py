from util import *


@apply(given=True)
def apply(eq, i):
    ((r, t), ((s, (S[0], S[t])), S[s[:t].bvar])), S[r[t]] = eq.of(Equal[Conditioned[Indexed, Equal[Sliced]]])
    # assert t >= 0
    assert s.is_random and r.is_random
    return All[i:t](Equal(r[t] | s[i], r[t]))


@prove
def prove(Eq):
    from Lemma import Random, Set, Bool, Nat

    b = Symbol(integer=True, positive=True)
    s = Symbol(shape=(oo, b), real=True, random=True) # states / observation
    r = Symbol(shape=(oo,), real=True, random=True) # rewards
    t = Symbol(integer=True) # time counter
    i = Symbol(integer=True)
    Eq << apply(
        Equal(r[t] | s[:t], r[t]), i) # history-irrelevant conditional independence assumption

    Eq << Random.All_IndepJointFun.All_Indep_Fun.All_Measurable.All_Measurable.apply(Eq[0])

    j = Symbol(integer=True, nonnegative=True)
    Eq << Eq[2][j]

    Eq << Nat.All.forall_const_of_true.apply(Eq[-1], j)

    Eq << Eq[-1].this.apply(Nat.All.limits.subst.offset, -1)

    Eq << Eq[-1].this.apply(Nat.All.limits.subst.offset, -t)

    j = Eq[-1].variable
    Eq << Bool.Function.All.apply(Eq[-1])

    Eq << Eq[-1].this.lhs.reversed

    Eq << Eq[-1].this.lhs.apply(Nat.Le.given.Lt.One)

    Eq << Eq[-1].subs(t, i)

    Eq << Eq[-1].subs(j, t)



    Eq << Bool.Imp.All_Imp.apply(Eq[1])

    Eq << Eq[-1].this.find(Element).apply(Set.Lt.of.In_Ico)




if __name__ == '__main__':
    run()
# created on 2023-04-19
