module

public import Mathlib.Data.Vector.MapLemmas
public import Theorem.List.LengthRange.eq.Length
public import Def.Data.List.List.Basic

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

def indices (s : Slice) (n : ℕ) : Vector (Fin n) (s.length n) :=
  ⟨s.range n, LengthRange.eq.Length (s := s) (n := n)⟩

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


/-- Elementwise application of a binary function to finitely indexed functions.
The function type comes after the first argument so that `a.map₂ f b` reads the same as
on `List.Vector`; with `f` first, dot notation would unify `a : Fin n → α` with `α → β → γ`. -/
def Function.map₂ (a : Fin n → α) (f : α → β → γ) (b : Fin n → β) : Fin n → γ :=
  fun i => f (a i) (b i)

/-- Elementwise application of a unary function to a finitely indexed function, the function view
of `List.Vector.map`. The function comes after the vector so that `v.map f` reads the same as on
`List.Vector`. -/
def Function.map (v : Fin n → α) (f : α → β) : Fin n → β :=
  fun i => f (v i)

/-- Prepend an element to a function on `Fin n`, the function view of `List.Vector.cons`. The
element type of the result is constant, so the family argument of `Fin.cons` is pinned here. -/
def Function.cons (a : α) {n : ℕ} (v : Fin n → α) : Fin (n + 1) → α :=
  Fin.cons a v

/-- `Function.cons a v` at `0` is `a`, the function view of `List.Vector.get` at the head. -/
@[simp] theorem Function.cons_zero (a : α) {n : ℕ} (v : Fin n → α) :
    Function.cons a v (0 : Fin (n + 1)) = a :=
  rfl

/-- The first `m` entries of a function on `Fin (m + n)`, the function view of
`List.Vector.take`. -/
def Function.take (m : ℕ) {n : ℕ} (v : Fin (m + n) → α) : Fin m → α :=
  fun i => v (Fin.castAdd n i)

/-- The last `n` entries of a function on `Fin (m + n)`, the function view of
`List.Vector.drop`. -/
def Function.drop (m : ℕ) {n : ℕ} (v : Fin (m + n) → α) : Fin n → α :=
  fun j => v (Fin.natAdd m j)

/-- The function view of `List.Vector.range`: the identity map on `Fin n`. -/
def Function.range (n : ℕ) : Fin n → Fin n :=
  fun i => i

/-- The function view of `List.Vector.replicate`: the constant map. -/
def Function.replicate (n : ℕ) (a : α) : Fin n → α :=
  fun _ => a

/-- The function view of `List.Vector.head`: the first entry of `v : Fin (n + 1) → α`. -/
def Function.head {n : ℕ} {α : Type*} (v : Fin (n + 1) → α) : α :=
  v ⟨0, Nat.succ_pos n⟩

/-- The function view of `List.Vector.headD`: the first entry, or `d` when `n = 0`. -/
def Function.headD {n : ℕ} {α : Type*} (v : Fin n → α) (d : α) : α :=
  if h : 0 < n then v ⟨0, h⟩ else d

namespace Slice

/-- The function view of `List.Vector.indices`: the entry at `i` is the `i`-th index of the
slice. -/
def indices (s : Slice) (n : ℕ) : Fin (s.length n) → Fin n :=
  fun i => (List.Vector.indices s n).get i

end Slice

/-- The function view of `List.Vector.tail`: drop the first entry, so the entry at `i` is
`v (i + 1)`. -/
def Function.tail {n : ℕ} {α : Type*} (v : Fin (n + 1) → α) : Fin n → α :=
  fun i => v i.succ

/-- The function view of `List.Vector.push`: append `a`, giving a function on `Fin (n + 1)`. -/
def Function.push {n : ℕ} {α : Type*} (v : Fin n → α) (a : α) : Fin (n + 1) → α :=
  fun i => if h : (i : ℕ) < n then v ⟨i, h⟩ else a

/-- The function view of `List.Vector.cast`: transport `v` along an equality `n = n'`. -/
def Function.cast {n n' : ℕ} {α : Type*} (v : Fin n → α) (h : n = n') : Fin n' → α :=
  fun i => v (Fin.cast h.symm i)

/-- The function view of `List.Vector.unflatten`: read `Fin m → Fin n → α` by pairing the
indices through `finProdFinEquiv`, mirroring `Function.flatten`. -/
def Function.unflatten {m n : ℕ} {α : Type*} (v : Fin (m * n) → α) : Fin m → Fin n → α :=
  fun i j => v (finProdFinEquiv (i, j))

/-- The function view of `List.Vector.getSlice`: the slice entries as a function on
`Fin (s.length n)`. Named `getSliceFin` because `Function.getSlice` is already the `ℕ`-indexed
slicing def in `Notation.Fun`. -/
def Function.getSliceFin {n : ℕ} {α : Type*} (v : Fin n → α) (s : Slice) : Fin (s.length n) → α :=
  fun i => v (Slice.indices s n i)

/-- The function view of `List.Vector.sum`: sum the entries of `v : Fin n → α` in order. -/
def Function.sumFin {n : ℕ} {α : Type*} [Add α] [Zero α] (v : Fin n → α) : α :=
  (List.ofFn v).sum

/-- The function view of `List.Vector.prod`: multiply the entries of `v : Fin n → α` in order. -/
def Function.prodFin {n : ℕ} {α : Type*} [Mul α] [One α] (v : Fin n → α) : α :=
  (List.ofFn v).prod

/-- The function view of `List.Vector.val`: the entries of `v : Fin n → α` as a list. -/
def Function.val {n : ℕ} {α : Type*} (v : Fin n → α) : List α := List.ofFn v

/-- The function view of `List.Vector.length`: a function on `Fin n` has length `n`. -/
def Function.length {n : ℕ} {α : Type*} (_ : Fin n → α) : ℕ := n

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
