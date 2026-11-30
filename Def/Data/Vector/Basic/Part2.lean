module

public import Def.Data.Vector.Basic
public import Lemma.Nat.EqAddMulDiv

@[expose] public section
open Nat Lean


namespace List.Vector

def transpose (xs : Vector (Vector α n) m) : Vector (Vector α m) n :=
  (range n).map fun j => (range m).map fun i => xs[i][j]

def splitAt {s : List ℕ} (v : Vector α s.prod) (d : ℕ) : Vector (Vector α (s.drop d).prod) (s.take d).prod :=
  -- Inline of List.Prod.eq.MulProdS: that Theorem module imports Theorem.Nat.Mul,
  -- whose public `Comm` clashes with Theorem.Nat.Add pulled in via LengthRange.
  let v : Vector α ((s.take d).prod * (s.drop d).prod) :=
    cast (by simp [List.prod_take_mul_prod_drop]) v
  v.unflatten

end List.Vector

/-- The function view of `List.Vector.splitAt`: reshape `v` into
`(s.take d).prod` rows of length `(s.drop d).prod`. The flat index is
`j + (s.drop d).prod * i`, the same order as `finProdFinEquiv`. -/
def Function.splitAt {s : List ℕ} {α : Type*} (v : Fin s.prod → α) (d : ℕ) :
    Fin (s.take d).prod → Fin (s.drop d).prod → α :=
  fun i j =>
    v ⟨j.1 + (s.drop d).prod * i.1, by
      have hi : i.1 < (s.take d).prod := i.isLt
      have hj : j.1 < (s.drop d).prod := j.isLt
      have hprod : (s.take d).prod * (s.drop d).prod = s.prod :=
        List.prod_take_mul_prod_drop s d
      calc
        j.1 + (s.drop d).prod * i.1
          < (s.drop d).prod + (s.drop d).prod * i.1 := Nat.add_lt_add_right hj _
        _ = (s.drop d).prod * (i.1 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ (s.drop d).prod * (s.take d).prod := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
        _ = (s.take d).prod * (s.drop d).prod := Nat.mul_comm _ _
        _ = s.prod := hprod⟩

namespace List.Vector

@[app_unexpander map]
meta def map.unexpand : PrettyPrinter.Unexpander
  | `($_ $f:term $s:term) =>
    `($s.$(mkIdent `map) $f)
  | _ =>
    throw ()

end List.Vector

def List.Vector.repeat (x : Vector α n) (m : ℕ) : Vector α (m * n) :=
  (List.Vector.replicate m x).flatten

def List.Vector.resize [Zero α] (x : Vector α n) (n' : ℕ) : Vector α n' :=
  cast (congrArg (List.Vector α) (EqAddMulDiv _ _)) (x.repeat (n' / n) ++ Vector.replicate (n' % n) (0 : α))

