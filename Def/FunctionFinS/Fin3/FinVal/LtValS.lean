module
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section


/-- Prefix part of a shaped path. -/
def Function.mhShapeFst {n : ℕ} {i j : Fin n} (_hij : i.val < j.val)
    (p : Fin n → Fin 3) (r : Fin i.val) : Fin 3 :=
  p ⟨r.val, by
    have _hs := r.is_lt
    have _hi := i.is_lt
    omega⟩
