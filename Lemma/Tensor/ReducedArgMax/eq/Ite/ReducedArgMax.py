from util import *


@apply
def apply(self):
    ecs = []
    for e, c in self.of(ReducedArgMax[Piecewise]):
        ecs.append((ReducedArgMax(e), c))

    return Equal(self, Piecewise(*ecs))


@prove
def prove(Eq):
    from Lemma import Bool, Nat

    m = Symbol(integer=True, positive=True)
    f, g = Function(real=True, shape=(m,))
    x, a, b = Symbol(real=True)
    Eq << apply(ReducedArgMax(Piecewise((f(x), a > b), (g(x), True))))

    Eq << Bool.BFn_Ite.given.OrAndS.apply(Eq[0])

    Eq << Eq[-1].this.args[0].apply(Nat.Eq.EqIte)

    Eq << Eq[-1].this.find(And).apply(Nat.Eq.EqIte, invert=True)





if __name__ == '__main__':
    run()
# created on 2021-12-17
# updated on 2023-05-10
