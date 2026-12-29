module
public import Def.LinearAlgebra.Matrix.FunSlice


@[expose] public section

/-- Unit-step slice `V[start:stop]` of `ℕ → Fin d → α` as a matrix.
Each entry stays in `α`, so this coercion is computable. -/
instance {d : ℕ} {α : Type*} {start stop : ℤ} :
  Coe (FunSlice.Out (Fin d → α) ⟨start, stop, (1 : ℤ)⟩)
    (Matrix (Fin (stop.toNat - start.toNat)) (Fin d) α) where
  coe := Matrix.ofFunSlice

/-- Prefix slice `V[:n]` of `ℕ → Fin d → α` as a matrix.
Each entry stays in `α`, so this coercion is computable. -/
instance {n d : ℕ} {α : Type*} :
  Coe (FunSlice.Out (Fin d → α) ⟨(0 : ℤ), (n : ℤ), (1 : ℤ)⟩)
    (Matrix (Fin n) (Fin d) α) where
  coe := Matrix.ofFunSlicePrefix

/-- Prefer the cast `(V[n:n+1] : α ^ (1 × d))` for a singleton slice.
`CoeOut` (not plain `Coe`) so `n` need not appear in the target `Fin 1`;
body casts `ofFunSlice` along `funSlice_singleton_length` (no call-site wrapper). -/
instance (priority := high) {d n : ℕ} {α : Type*} :
  CoeOut (FunSlice.Out (Fin d → α) ⟨(n : ℤ), (n : ℤ) + 1, (1 : ℤ)⟩)
    (Matrix (Fin 1) (Fin d) α) where
  coe s := (Matrix.funSlice_singleton_length n) ▸ Matrix.ofFunSlice s
