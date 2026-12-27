module
public import Def.Data.List.Mul
@[expose] public section


/--
Output shape of `Tensor.mul`.

Right-align the shapes (left-pad `1`s), then take `Nat.lcm` on each axis.
`lcm 0 x = 0`, so a zero-size axis stays zero.
-/
def List.mul_shape (s s' : List ℕ) : List ℕ :=
  let n := s.length ⊔ s'.length
  (Tensor.pad1 s n).zipWith Nat.lcm (Tensor.pad1 s' n)

namespace Tensor
export List (mul_shape)
end Tensor
