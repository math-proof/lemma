from util import *

@apply(given=True)
def apply(given):
    from Lemma.Finset.Alpha.gt.Zero import alpha
    from Lemma.Finset.H.eq.Add.definition import H
    from Lemma.Finset.K.eq.Add.definition import K

    (x, j), (S[j], n) = given.of(All[Indexed > 0, Tuple[1, Expr]])
    return Equal(alpha(x[:n]), H(x[:n]) / K(x[:n]))


@prove
def prove(Eq):
    from Lemma import Finset, Bool, Nat, List
    from Lemma.Finset.Alpha.gt.Zero import alpha
    from Lemma.Finset.H.eq.Add.definition import H
    from Lemma.Finset.K.eq.Add.definition import K

    x = Symbol(integer=True, shape=(oo,))
    n = Symbol(integer=True, positive=True)
    j = Symbol(integer=True)
    Eq << apply(All[j:1:n](x[j] > 0))

    Eq << Bool.Cond.given.Imp.ImpNot.apply(Eq[1], cond=n >= 3)

    Eq.case1, Eq.case2 = Bool.Imp.ImpAnd_Not.ImpAnd.apply(Eq[-1], cond=n < 2)

    Eq << Eq.case1.this.lhs.apply(Nat.Lt.Is.Eq.squeeze)

    Eq << Eq[-1].this.apply(Bool.IffImpSAndEq)

    Eq << Eq[-1].this.find(alpha).defun()

    Eq << Eq[-1].this.find(H).defun()

    Eq << Eq[-1].this.find(K).defun()

    Eq << Eq.case2.this.apply(Bool.IffImpSAndEq)

    Eq << Eq[-1].this.find(alpha).defun()

    Eq << Eq[-1].this.find(alpha).defun()

    Eq << Eq[-1].this.find(H).defun()

    Eq << Eq[-1].this.find(K).defun()

    Eq << Eq[-1].this.rhs.rhs.expand()

    n_ = Symbol('n', domain=Range(3, oo))
    Eq << List.AlphaMapRange.eq.Div.All_ImpLe1_Imp_Gt_0.Gt_0.induct.apply(Eq[0].subs(n, n_))

    Eq << Nat.All.forall_const_of_true.apply(Eq[-1], n_)

    _n = Eq[-1].variable
    Eq << Bool.Function.All.apply(Eq[-1])

    Eq << Eq[-1].subs(_n, n)





if __name__ == '__main__':
    run()

# created on 2020-09-24
# updated on 2023-05-21



from . import induct
from . import offset0
