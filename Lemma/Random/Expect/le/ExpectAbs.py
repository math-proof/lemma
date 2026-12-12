from util import *


@apply
def apply(self):
    expr, *limits = self.of(Expectation)
    return LessEqual(self, Expectation(Abs(expr), *limits), evaluate=False)


@prove
def prove(Eq):
    from Lemma import Random, Int

    D = Symbol(integer=True, positive=True)
    θ = Symbol(real=True, shape=(D,))
    x = Symbol(random=True, real=True)
    f = Function(real=True)
    Eq << apply(Expectation[θ](f(x)))

    Eq << Int.GeAbs.apply(f(x.bvar))

    Eq << Random.LeIntegralS.Integrable.Integrable.All_Le.apply(Eq[-1], (x,), (θ,))












if __name__ == '__main__':
    run()
# created on 2023-04-15
