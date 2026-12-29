module
public import Mathlib.Data.Nat.GCD.Basic
@[expose] public section


/--
Row-major wrap of a flat index `i` of `out` back into shape `s`.

On each axis: `(coord_out % out_axis) % s_axis`.
Requires `s.length = out.length`.
-/
@[expose]
def List.wrapFlat : List ℕ → List ℕ → ℕ → ℕ
  | n :: s, k :: tout, i =>
    (i / tout.prod % k % n) * s.prod + List.wrapFlat s tout i
  | _, _, _ => 0
