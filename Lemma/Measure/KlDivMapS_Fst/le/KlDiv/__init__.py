from util import *


@apply(given=True)
def apply(ne_zero_lhs, ne_zero_rhs, y):
    (x_lhs, x_var), *weights_lhs = ne_zero_lhs.of(Unequal[Pr[Equal], 0])
    (x_rhs, S[x_var]), *weights_rhs = ne_zero_rhs.of(Unequal[Pr[Equal], 0])

    return GreaterEqual(KL(Pr(Equal(x_lhs, x_var) & Equal(y, y.bvar), *weights_lhs), Pr(Equal(x_rhs, x_var) & Equal(y, y.bvar), *weights_rhs)),
                        KL(Pr(Equal(x_lhs, x_var), *weights_lhs), Pr(Equal(x_rhs, x_var), *weights_rhs)))

@prove
def prove(Eq):
    from Lemma import Random, Real, Nat


    D, m, n = Symbol(integer=True, positive=True)
    θ, θ_quote = Symbol(real=True, shape=(D,))
    x = Symbol(random=True, real=True, shape=(m,))
    y = Symbol(random=True, real=True, shape=(n,))
    Eq << apply(Unequal(Pr[θ](x), 0),
                Unequal(Pr[θ_quote](x), 0), y)

    Eq << Eq[-1].this.find(KL).apply(Random.KL.eq.Integral, order=lambda s : str(s))

    Eq << Eq[-1].this.find(KL).apply(Random.KL.eq.Integral)

    Eq << Random.All_EqProb_Joint.SinglePSpacePi.apply(Eq[0], y, spread_weight=True)

    Eq << Random.All_EqProb_Joint.SinglePSpacePi.apply(Eq[1], y, spread_weight=True)

    Eq << Eq[-3].subs(Eq[-2], Eq[-1])

    Eq << Eq[-1].this.lhs.find(Log).apply(Real.LogMul.eq.AddLogS.of.Ne_0.Ne_0, pivot=2)

    Eq << Eq[-1].this.lhs.expr.apply(Nat.Mul_Add.eq.AddMulS)

    Eq << Eq[-1].this.lhs.apply(Real.Integral_Add.eq.AddIntegralS)

    Eq << Eq[-1].this.lhs.args[1].apply(Real.Integral.limits.swap)

    Eq << Eq[-1].this.lhs.args[1].apply(Real.Integral.limits.separate)

    Eq << Eq[-1].this.find(Integral[Pr[Conditioned]]).apply(Random.All_Eq1Integral_ProbCond)

    Eq << Eq[-1].this.lhs.apply(Real.Integral.limits.swap)

    Eq << Eq[-1].this.lhs.apply(Real.Integral.limits.separate)

    Eq << Eq[-1].this.find(Integral[Mul[~Integral]]).apply(Random.Integral.eq.KL)

    Eq << Random.KLProbSConditioned.ge.Zero.apply(*Eq[-1].find(KL).args)

    Eq << Nat.Ge_0.Mul.of.Ge_0.apply(Eq[-1], Pr[θ](Equal(x, x.bvar)))

    Eq << Real.Ge_0.Integral.of.Ge_0.apply(Eq[-1], (x.bvar,))




if __name__ == '__main__':
    run()
# created on 2023-03-25
# updated on 2023-03-26
from . import sum
