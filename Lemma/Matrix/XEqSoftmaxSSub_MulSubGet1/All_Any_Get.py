from util import *


@apply(given=True)
def apply(visible, A):
    (entry, j_limit), i_limit = visible.of(All[Any])
    i, S[0], n = i_limit
    j, S[0], m = j_limit
    Ξ, S[i], S[j] = entry.of(Indexed)
    assert A.shape == Ξ.shape == (n, m)
    assert A.is_real and Ξ.dtype.is_bool

    mask = Bool(Ξ)
    bias = (mask - 1) * oo
    return Equal(softmax(A + bias), softmax(A * mask + bias))


@prove(proved=False)
def prove(Eq):
    n, m = Symbol(integer=True, nonnegative=True)
    A = Symbol(shape=(n, m), real=True)
    Ξ = Symbol(shape=(n, m), bool=True)
    i, j = Symbol(integer=True)
    Eq << apply(All[i:n](Any[j:m](Ξ[i, j])), A)


if __name__ == '__main__':
    run()
# created on 2022-04-26
