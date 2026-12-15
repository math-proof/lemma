from util import *


@apply
def apply(self):
    (((s, k), S[s[k].bvar]), S[s[:k].as_boolean()]), (S[k], S[0], n) = self.of(Product[Pr[Conditioned[Equal[Indexed]]]])
    return Equal(self, Pr(s[:n]), evaluate=False)


@prove
def prove(Eq):
    from Lemma import Random, Tensor, Finset, Nat

    b = Symbol(integer=True, positive=True)
    s = Symbol(shape=(oo, b), real=True, random=True)  # states / observation
    k = Symbol(integer=True)  # time step counter
    n = Symbol(integer=True, nonnegative=True, given=False)  # total time step
    Eq << apply(Product[k:n](Pr(s[k] | s[:k])))


    Eq << Eq[0].subs(n, n + 1)

    Eq << Eq[-1].this.lhs.apply(Finset.Prod.eq.Mul.pop)

    Eq << Eq[-1].subs(Eq[0])

    Eq << Eq[-1].this.find(Pr[Conditioned]).apply(Random.All_EqProb_Cond.SinglePSpacePi)

    Eq << Eq[-1].this.find(Equal & Equal).apply(Tensor.Stack.UFn.Is.Stack)

    Eq << Imply(Eq[0], Eq[1], plausible=True)

    Eq << Nat.Eq_IteEq_0.All_ImpEqS.apply(Eq[-1], n=n, start=0)




if __name__ == '__main__':
    run()
# created on 2023-04-08
