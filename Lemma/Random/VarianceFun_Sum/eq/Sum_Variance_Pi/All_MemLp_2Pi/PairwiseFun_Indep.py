from util import *


@apply(given=True)
def apply(eq_conditioned, n=None):
    ((x, k), S[x[:k].as_boolean()]), S[x[k]] = eq_conditioned.of(Equal[Conditioned[Indexed]])
    if n is None:
        n = k
    return Equal(Variance(ReducedSum(x[:n])), Sum[k:n](Variance(x[k])))


@prove
def prove(Eq):
    from Lemma import Random, Bool, Finset, Vector

    x = Symbol(real=True, shape=(oo,), random=True)
    n = Symbol(integer=True)
    Eq << apply(Equal(x[n] | x[:n], x[n]))

    Eq << Eq[1].lhs.this.find(ReducedSum).apply(Vector.Sum.eq.Sum_Get)

    Eq << Eq[-1].this.rhs.apply(Random.Var.Sum.eq.Add.Sum)

    Eq.eq_var = Eq[-1].this.find(Sum[2]).apply(Finset.Sum_Add.eq.AddSumS)

    j, i = Eq.eq_var.find(Sum[2]).variables
    Eq << Random.EqCovariance.MemLp_2Pi.MemLp_2Pi.Indep.Ne.apply(Eq[0], j)

    Eq.infer = Eq[-1].subs(n, i)

    Eq << Eq.eq_var.this.find(Sum[2]).apply(Finset.Sum.eq.Sum_MulBool)

    Eq << Eq[-1].this.find(functions.Bool).apply(Bool.Bool.eq.Ite)

    Eq << Bool.Ite.Function_Eq.apply(Eq.infer, Eq[-1].find(Piecewise))

    Eq << Eq[-2].subs(Eq[-1])

    t = Symbol(integer=True)
    Eq.infer = Eq.infer.subs(i, t).subs(j, i).subs(t, j)

    Eq << Eq[-1].this.find(Sum[2]).apply(Finset.Sum.eq.Sum_MulBool)

    Eq << Eq[-1].this.find(functions.Bool).apply(Bool.Bool.eq.Ite)

    Eq << Bool.Ite.Function_Eq.apply(Eq.infer, Eq[-1].find(Piecewise))

    Eq << Eq[-2].subs(Eq[-1])


    Eq << Bool.Ite.Function_Eq.apply(Eq.infer, Eq[-1].find(Piecewise))
    Eq << Eq[-2].subs(Eq[-1])




if __name__ == '__main__':
    run()
# created on 2023-04-19

# updated on 2023-05-02
