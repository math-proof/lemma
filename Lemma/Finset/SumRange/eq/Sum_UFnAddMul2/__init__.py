from util import *


@apply
def apply(self, *, simplify=True):
    expr, (i, rgn) = self.of(Sum)
    a, b, S[2] = rgn.of(Range)
    rhs = Sum[i:a // 2:(b + (a + 1) % 2) // 2](expr._subs(i, 2 * i + a % 2))
    if simplify:
        rhs = rhs.simplify()
    return Equal(self, rhs)


@prove
def prove(Eq):
    from Lemma import Bool, Nat, Finset, Int

    i, a, b = Symbol(integer=True)
    f = Symbol(shape=(oo,), real=True)
    Eq << apply(Sum[i:Range(a, b, 2)](f[i]))

    Eq << Bool.Cond.given.Imp.ImpNot.apply(Eq[0], cond=Equal(a % 2, 0))

    Eq << Eq[-1].this.lhs.apply(Int.Odd.of.Ne_0)

    Eq <<= Bool.FunctionEq.FunctionEq.apply(Eq[-3]), Bool.FunctionEq.FunctionEq.apply(Eq[-1])

    Eq <<= Eq[-2].this.lhs.apply(Nat.OddAdd_1.of.Even, ret=0), Eq[-1].this.lhs.apply(Nat.EvenAdd_1.of.Odd, ret=0)

    Eq <<= Bool.Imp_AndEq.given.Imp_AndEq.apply(Eq[-2], 1), Bool.Imp_AndEq.given.Imp_AndEq.apply(Eq[-1], 1)

    Eq <<= Bool.Imp_And.given.Imp.delete.apply(Eq[-2]), Bool.Imp_And.given.Imp.delete.apply(Eq[-1])

    Eq << Eq[-2].this.lhs.apply(Finset.SumRange.eq.Sum_UFnMul2.of.Even, Eq[0].lhs)

    Eq << Eq[-1].this.lhs.apply(Finset.SumRange.eq.Sum_UFnAddMul2.of.Odd, Eq[0].lhs)




if __name__ == '__main__':
    run()
# created on 2023-05-30

from . import of
