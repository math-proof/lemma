module

public import Mathlib.Data.Vector.MapLemmas
public import Lemma.List.LengthRange.eq.Length
public import Lemma.Nat.EqAddMulDiv
public import Instance.Data.Fin.Append
public import Def.Data.List.List.Basic
public import Def.FunctionFin.List
public import Def.Function.FunFinS.Nat
public import Def.Function.FunFin.Nat.Type
public import Def.FunctionFin.Nat
public import Def.FunctionFin.Type
public import Def.FunctionFin.Type.Type
public import Def.FunctionFin.FunctionFin.FunctionFin.Function_Function
public import Def.FunctionFin.FunctionFin.Function
public import Def.FunctionFin.FunctionFinAdd_1.Type
public import Def.FunctionFin.FunctionFinSub.Nat
public import Def.FunctionFin.FunctionFinMin.Nat
public import Def.FunctionFin.FunctionFin

public import Def.Vector.Vector.Slice.Nat
public import Def.Slice.FunFinS.Nat
@[expose] public section
open Nat Lean


namespace List.Vector

def sum [Add α] [Zero α] : Vector α n → α
  | ⟨v, _⟩ => v.sum

def prod [Mul α] [One α] : Vector α n → α
  | ⟨v, _⟩ => v.prod

def headD : Vector α n → α → α
  | ⟨v, _⟩, d => v.headD d

def push {n : ℕ} (v : Vector α n) (x : α) : Vector α (n + 1) :=
  match n with
  | 0 => x ::ᵥ .nil
  | _ + 1 => v.head ::ᵥ (push v.tail x)

def range (n : Nat) : Vector (Fin n) n :=
  ⟨
    List.range n |>.pmap
      (
        fun i hi =>
          ⟨i, (List.mem_range (n := n) (m := i)).mp hi⟩
      )
      (by simp),
    by simp
  ⟩

def flatten (xs : Vector (Vector α n) m) : Vector α (m * n) :=
  ⟨(xs.toList.map Vector.toList).flatten, by simp_all [Function.comp_def, List.map_const']⟩

def array_slice (L : Vector α n) (start : Nat) (step : Nat) : Vector α (min step (n - start)) :=
  (take step ∘ drop start) L

def unflatten (xs : Vector α (m * n)) : Vector (Vector α n) m :=
  (range m).map fun i : Fin m =>
    -- Inline of Nat.EqMin_SubMulS: that Theorem module and
    -- Theorem.List.LengthRange.eq.Length both export a public `left`.
    cast (by
      rw [Nat.mul_comm m n, Nat.mul_comm (i : ℕ) n, ← Nat.mul_sub_left_distrib]
      rw [Nat.min_eq_left (Nat.le_mul_of_pos_right n (Nat.sub_pos_of_lt i.isLt))])
      (xs.array_slice (i * n) n)

/--
Python-like slicing operator for List/Vector
useage examples:
```lean
def s : List ℕ := List.range 10
-- def s : List.Vector (Fin 10) 10 := List.Vector.range 10
#eval s[-1:-1:-1]   -- []
#eval s[-1:-10:-1]  -- [9, 8, 7, 6, 5, 4, 3, 2, 1]
#eval s[9:0:-1]     -- [9, 8, 7, 6, 5, 4, 3, 2, 1]
#eval s[-10:-11:-1] -- [0]
#eval s[0:-1:-1]    -- []
#eval s[-20:-9]     -- [0]
#eval s[1:-2:5]     -- [1, 6]
#eval s[0:9:2]      -- [0, 2, 4, 6, 8]
#eval s[-2:0:-2]    -- [8, 6, 4, 2]
#eval s[-2:]        -- [8, 9]
#eval s[-2::-2]     -- [8, 6, 4, 2, 0]
#eval s[2::2]       -- [2, 4, 6, 8]
#eval s[::3]        -- [0, 3, 6, 9]
#eval s[::-3]       -- [9, 6, 3, 0]
```
-/
def getSlice (L : Vector α n) (s : Slice) : Vector α (s.length n) :=
  (indices s L.length).map fun i => L[i]

/-- Infoview: reverse `getSlice` to Python slice syntax. -/
@[app_unexpander getSlice]
meta def getSlice.unexpand := Slice.getSliceUnexpand

end List.Vector

/-- The function view of `List.Vector.unflatten`: read `Fin m → Fin n → α` by pairing the
indices through `finProdFinEquiv`, mirroring `Function.flatten`. -/
def Function.unflatten {m n : ℕ} {α : Type*} (v : Fin (m * n) → α) : Fin m → Fin n → α :=
  fun i j => v (finProdFinEquiv (i, j))

/-- The function view of `List.Vector.getSlice`: the slice entries as a function on
`Fin (s.length n)`. Named `getSliceFin` because `Function.getSlice` is already the `ℕ`-indexed
slicing def in `Notation.Fun`. -/
def Function.getSliceFin {n : ℕ} {α : Type*} (v : Fin n → α) (s : Slice) : Fin (s.length n) → α :=
  fun i => v (Slice.indices s n i)

/-- The function view of `List.Vector.array_slice`: the slice as a function on
`Fin (min step (k - start))`. -/
def Function.array_slice {k : ℕ} {α : Type*} (L : Fin k → α) (start : ℕ) (step : ℕ) :
    Fin (min step (k - start)) → α :=
  fun i => L ⟨start + i, by omega⟩

/-- The function view of `List.Vector.flatten`: read `Fin (m * n)` through
`finProdFinEquiv` as a pair in `Fin m × Fin n` and apply the curried function. -/
def Function.flatten {m n : ℕ} {α : Type*} (v : Fin m → Fin n → α) : Fin (m * n) → α :=
  fun i => v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- The function view of `List.Vector.repeat`: tile `v` `m` times, giving `Fin (m * n) → α`. -/
def Function.repeat {n : ℕ} {α : Type*} (v : Fin n → α) (m : ℕ) : Fin (m * n) → α :=
  Function.flatten (Function.replicate m v)

/-- The function view of `List.Vector.resize`: tile `v` up to `n' / n` copies and pad the
rest with `0`. -/
def Function.resize [Zero α] {n : ℕ} (v : Fin n → α) (n' : ℕ) : Fin n' → α :=
  cast (congrArg (fun k => Fin k → α) (EqAddMulDiv n' n))
    (v.repeat (n' / n) ++ Function.replicate (n' % n) (0 : α))
