from util import *


@apply
def apply(eq_R):
    ((R, t), (S[R], k)), R[k - t] = eq_R.of(Equal[Transpose[Indexed] @ Indexed])
    return Equal(eq_R.lhs, Piecewise((R[k - t], k >= t), (R[t - k].T, True)))

@prove
def prove(Eq):
    from Lemma import Set, Bool, Nat, Tensor, Real

    # n denotes sequence length (seq_length)
    n = Symbol(integer=True, positive=True)
    # d denotes embedding size which must be even
    d = Symbol(integer=True, positive=True, even=True)
    # R denotes rotary matrix
    R = Symbol(shape=(n, d, d), real=True)
    # k, t denote token index
    j, k, t = Symbol(integer=True)
    Eq << apply(Equal(R[t].T @ R[k], R[k - t]))


    Eq << Real.Log.ge.Sub1Div1.of.Gt_0.domain_defined.apply(Eq[0], k)

    Eq << Bool.Function.All.apply(Eq[-1])

    Eq << Eq[-1].this(t).find(Max).simplify()

    Eq << Eq[-1].this(t).find(Min).simplify()

    Eq << Eq[-1].this.lhs.apply(Set.In_Ico.given.Ge.Le_Sub_1)

    Eq << Eq[-1].this(k).find(Less).simplify()

    Eq << Eq[-1].subs(k, j).subs(t, k).subs(j, t)

    Eq << Eq[-1].this.rhs.apply(Tensor.EqTranspose.of.Eq)

    Eq << Eq[-1].this.lhs.reversed

    Eq << Eq[-1].this.lhs.apply(Nat.Le.given.Lt)

    Eq << Bool.BFn_Ite.given.Imp.Imp.apply(Eq[1])



if __name__ == '__main__':
    run()
# created on 2023-09-16
