module
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section


/-- Suffix part of a shaped path. -/
def Function.mhShapeSnd {n : ℕ} {i j : Fin n} (_hij : i.val < j.val)
    (p : Fin n → Fin 3) (r : Fin (n - 1 - j.val)) : Fin 3 :=
  p ⟨j.val + 1 + r.val, by
    have _hs := r.is_lt
    have _hj := j.is_lt
    omega⟩
