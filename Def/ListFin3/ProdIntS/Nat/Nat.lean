module
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section


def List.ac_pu (u : List (Fin 3)) (i j : ℕ) : ℤ × ℤ × ℤ :=
  let s := (u.drop i).take (j - i)
  (s.count 0, s.count 1, s.count 2)
