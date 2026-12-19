from util import *


def markov_assumptions(x, y):
    # d is the number of output labels
    # n is the length of the sequence
    n, d = x.shape
    [S[n]] = y.shape

    k = Symbol(domain=Range(1, n))
    return Equal(x[k] | x[:k] & y[:k], x[k]), Equal(y[k] | y[:k], y[k] | y[k - 1]), Equal(y[k] | x[:k], y[k]), Unequal(Pr(x, y), 0)


def process_assumptions(x_independence_assumption, y_independence_assumption, xy_independence_assumption, xy_nonzero_assumption):
    x = x_independence_assumption.rhs.base
    y = y_independence_assumption.lhs.lhs.base
    assert y_independence_assumption.lhs.lhs == y_independence_assumption.rhs.lhs

    assert xy_nonzero_assumption.of(Unequal[0]) == Pr(x, y)

    assert xy_independence_assumption.rhs.base == y
    return x, y


@apply(given=True)
def apply(x_independence_assumption, y_independence_assumption, xy_independence_assumption, xy_nonzero_assumption, t=None):
    x, y = process_assumptions(x_independence_assumption, y_independence_assumption, xy_independence_assumption, xy_nonzero_assumption)
    n, _ = x.shape
    if t is None:
        t = Symbol(integer=True, domain=Range(n))
    i = Symbol(integer=True)
    return Equal(Pr(x[:t + 1], y[:t + 1]),
                    Pr(x[0] | y[0]) * Pr(y[0]) * Product[i:1:t + 1](Pr(y[i] | y[i - 1]) * Pr(x[i] | y[i])))


@prove
def prove(Eq):
    from Lemma import Random, Bool, Tensor, Nat, Rat, Finset

    d, n = Symbol(domain=Range(2, oo))
    x = Symbol(shape=(n, d), real=True, random=True)
    y = Symbol(shape=(n,), domain=Range(d), random=True)
    (Eq.x_independence, Eq.first_order_markov_assumption, Eq.xy_independence, Eq.xy_nonzero_assumption), Eq.factorization = apply(*markov_assumptions(x, y))

    x = Eq.x_independence.rhs.base
    y, k = Eq.first_order_markov_assumption.rhs.lhs.of(Indexed)
    Eq << Rat.Ne_0.of.Div1.gt.Zero.apply(Eq.x_independence)

    Eq << Random.Have.et.Have.All_NeProb_Joint1_2_0.SinglePSpacePi.apply(Eq[-1])

    Eq << Random.All_Imp_Ne0ProbCond.apply(Eq[-3], y[:k])

    Eq << Random.All_EqProb_Joint.SinglePSpacePi.apply(Eq[-2], x[:k + 1], y[k])

    Eq << Eq[-1].this.lhs.arg.apply(Tensor.Stack.Is.Stack.UFn, i=2, j=0)

    Eq << Random.All_EqProbCondJoint.cond.apply(Eq[-3], x[k], y[k])

    Eq << Eq[-1].this.lhs.find(And).apply(Tensor.Stack.Is.Stack.UFn, i=2, j=0)

    Eq << Eq[-3].subs(Eq[-1])

    Eq.xy_joint_probability = Random.All_EqProb_Joint.SinglePSpacePi.apply(Eq[2], x[:k])

    Eq << Eq[-1].subs(Eq.xy_joint_probability.reversed)

    Eq.recursion = Nat.Eq_Div.of.Eq.Ne_0.apply(Eq[0], Eq[-1])

    Eq << Random.NeProb.NeProb_Joint.Measurable.Measurable.Measurable.Measurable.EqMeasure_Count.EqMeasure_Count.EqMeasure_Count.EqMeasure_Count.joint_slice.apply(Eq.xy_nonzero_assumption, [k, k])

    Eq << Random.Indep.Indep_Joint.apply(Eq.x_independence)

    Eq << Random.IndepJoint.Indep_Joint.Indep.apply(Eq[-1], Eq.xy_independence)

    Eq << Random.All_All_All_FunctionNe_0EqProbS_Cond.CondIndepFunComap_InferInstanceComapLeHz.SinglePSpacePi.Measurable.Measurable.Measurable.apply(Eq[-1], Eq[0])

    Eq.recursion = Eq.recursion.subs(Eq[-1])

    Eq << Bool.Or.of.Cond.subst.apply(Eq[2], k, k + 1)

    Eq << Eq[-1].this.find(NotElement).simplify()

    Eq << Bool.All.All_OrNot.apply(Eq[-1])

    _, Eq.y_nonzero_assumption = Random.Have.et.Have.All_NeProb_Joint1_2_0.SinglePSpacePi.apply(Eq.xy_nonzero_assumption)

    Eq <<= Eq[-1] & Eq.y_nonzero_assumption

    Eq.y_joint_y_historic = Eq[-1].this.lhs.arg.apply(Tensor.GetSlice.Get.of.Eq)

    Eq << Random.All_Imp_Ne0ProbCond.apply(Eq.y_joint_y_historic, y[:k])

    Eq << Random.All_EqProbCondJoint.cond.apply(Eq[-1], Eq.x_independence.lhs.lhs)

    Eq.recursion = Eq.recursion.subs(Eq[-1])

    Eq.recursion = Eq.recursion.subs(Eq.first_order_markov_assumption)

    Eq << Random.Indep.Indep_Joint.apply(Eq.x_independence, wrt=y[:k])

    Eq << Random.All_All_All_FunctionNe_0EqProbS_Cond.CondIndepFunComap_InferInstanceComapLeHz.SinglePSpacePi.Measurable.Measurable.Measurable.apply(Eq.y_joint_y_historic, Eq[-1])

    Eq.recursion = Eq.recursion.subs(Eq[-1])

    Eq << Finset.EqProd.of.Eq.apply(Eq.recursion, (k, 1, k + 1))

    Eq << Eq[-1].this.rhs.limits_subs(Eq[-1].rhs.variable, Eq.factorization.rhs.args[-1].variable)

    Eq << Eq[-1] * Eq[-1].lhs.args[0].base

    Eq.first = Eq.xy_joint_probability.subs(k, 1)

    Eq << Eq[-1].subs(Eq.first)

    t = Eq.factorization.rhs.args[-1].limits[0][2] - 1
    Eq << Bool.Or.of.Cond.subst.apply(Eq[-1], k, t)

    Eq << Eq[-1].this.find(NotElement).simplify()

    Eq << Bool.All.All_OrNot.apply(Eq[-1])

    Eq <<= Eq[-1] & Eq.first

    # reference: Neural Architectures for Named Entity Recognition.pdf




if __name__ == '__main__':
    run()
# created on 2020-12-17
# updated on 2023-05-20
from . import mdp
