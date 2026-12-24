from util import *


@apply(given=True)
def apply(eq_given):
    ((((a, S[a.bvar]), (s, S[s.bvar])), [S[a], θ]), (S[a.bvar], S[0], m)), (phi_s, S[θ]) = eq_given.of(Equal[Stack[Pr[Conditioned[Equal[2]]]], Softmax[MatMul]])
    return Equal(
        Derivative[θ](log(Pr[a:θ](a | s))),
        (phi_s[a.bvar] - Expectation[a:θ](phi_s[a], given=s)))


@prove
def prove(Eq):
    from Lemma import Random, Real, Vector, Finset, Nat

    m, n = Symbol(integer=True, positive=True)
    φ = Function(real=True, shape=(m, n))
    θ = Symbol(real=True, shape=(n,))
    s, a = Symbol(integer=True, random=True)
    Eq << apply(Equal(Stack[a.bvar:m](Pr[a:θ](a | s)), softmax(φ(s.bvar) @ θ)))

    Eq << Eq[1].this.find(Expectation).apply(Random.Expect.eq.Sum_Mul_Prob)

    a = a.bvar
    Eq << Eq[0][a]

    Eq << Nat.Eq.Eq.UFn.apply(Eq[-1], log)

    Eq << Eq[-1].this.rhs.apply(Real.LogMul.eq.AddLogS.of.Ne_0.Ne_0)

    Eq << Real.EqGrad.of.Eq.apply(Eq[-1], [θ])

    Eq << Eq[-1].this.rhs.apply(Real.Grad.eq.Add)

    Eq << Eq[-1].this.find(Derivative[MatMul]).apply(Real.Grad_Add_Dot.simp)

    Eq << Eq[-1].this.find(Derivative[ReducedSum]).apply(Real.Grad.eq.ReducedSum)

    Eq << Eq[-1].this.find(Derivative[MatMul]).apply(Real.Grad_Add_Dot.simp)

    Eq << Eq[-1].this.find(ReducedSum).apply(Vector.Sum.eq.Sum_Get, a)

    Eq << Eq[-1].this.find(Mul[Sum]).apply(Finset.Mul.Sum.absorb, 1)

    Eq << Eq[3] * Eq[3].find(ReducedSum)

    Eq << Eq[-2].subs(Eq[-1].reversed)





if __name__ == '__main__':
    run()
# created on 2023-03-18
# updated on 2023-03-24
