from util import *


@apply
def apply(self):
    function, (i, a, b) = self.of(MatProd)
    assert i.is_integer
    front = function._subs(i, a)
#     b >= a => b + 1 >= a
    assert a + 1 <= b
    return Equal(self, MatMul(front, MatProd[i:a + 1:b](function)), evaluate=False)


@prove
def prove(Eq):
    from Lemma import Bool, Tensor, Nat

    i = Symbol(integer=True)
    n = Symbol(integer=True, nonnegative=True)
    m = Symbol(integer=True, positive=True)
    f = Function(real=True, shape=(m, m))
    Eq << apply(MatProd[i:n + 1](f(i)))

    Eq << Bool.Cond.given.Imp.ImpNot.apply(Eq[0], cond=n > 0)

    Eq << Eq[2].this.lhs.apply(Nat.Eq_0.of.Le_0)

    Eq << Bool.FunctionEq.FunctionEq.apply(Eq[-1])

    Eq << Bool.Imp.All_Imp.implicit_x.apply(Eq[1])

    n_ = Symbol('n', integer=True, positive=True)
    Eq << Nat.All.All.given_lt_succ.apply(Eq[-1], Eq[-1].variable, n_)

    Eq << Eq[-1].this.lhs.apply(Tensor.MatProd.eq.DotMatProd)
    Eq << Eq[-1].this.rhs.args[1].apply(Tensor.MatProd.eq.DotMatProd)


if __name__ == '__main__':
    run()
# created on 2020-11-16
