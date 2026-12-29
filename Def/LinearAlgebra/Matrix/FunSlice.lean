module
public import Mathlib.Data.Matrix.Basic
public import Notation.Fun
public import Syntax.Data.List


@[expose] public section

/-- Unit-step slice of `ℕ → Fin d → α` as a matrix.
Rows are `Fin (stop.toNat - start.toNat)`. -/
def Matrix.ofFunSlice {d : ℕ} {α : Type*} {start stop : ℤ}
  (s : FunSlice.Out (Fin d → α) ⟨start, stop, (1 : ℤ)⟩) :
  Matrix (Fin (stop.toNat - start.toNat)) (Fin d) α :=
  Matrix.of fun i a =>
    let rows : Fin (stop.toNat - start.toNat) → (Fin d → α) := s
    rows i a

/-- Prefix slice of `ℕ → Fin d → α` as a matrix. -/
def Matrix.ofFunSlicePrefix {n d : ℕ} {α : Type*}
  (s : FunSlice.Out (Fin d → α) ⟨(0 : ℤ), (n : ℤ), (1 : ℤ)⟩) :
  Matrix (Fin n) (Fin d) α :=
  Matrix.of fun i a =>
    let rows : Fin ((n : ℤ).toNat - (0 : ℤ).toNat) → (Fin d → α) := s
    rows ⟨(i : ℕ), by
      have h : (n : ℤ).toNat = n := Int.toNat_natCast n
      simp [h]⟩ a

/-- Length of the singleton integer slice `n:n+1`. -/
theorem Matrix.funSlice_singleton_length (n : ℕ) :
  ((n : ℤ) + 1).toNat - (n : ℤ).toNat = 1 := by
  have h0 : (n : ℤ).toNat = n := Int.toNat_natCast n
  have h1 : ((n : ℤ) + 1).toNat = n + 1 := by
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) from (by norm_cast)]
    exact Int.toNat_natCast (n + 1)
  omega

/-- Singleton slice `V[n:n+1]` as a 1-row matrix.
Used by the `CoeDep` instance; prefer the cast `(s : α ^ (1 × d))` at call sites. -/
def Matrix.ofFunSliceSingleton {d n : ℕ} {α : Type*}
  (s : FunSlice.Out (Fin d → α) ⟨(n : ℤ), (n : ℤ) + 1, (1 : ℤ)⟩) :
  Matrix (Fin 1) (Fin d) α :=
  Matrix.of fun i a =>
    let rows : Fin (((n : ℤ) + 1).toNat - (n : ℤ).toNat) → (Fin d → α) := s
    rows ⟨(i : ℕ), by
      have h := Matrix.funSlice_singleton_length n
      omega⟩ a
