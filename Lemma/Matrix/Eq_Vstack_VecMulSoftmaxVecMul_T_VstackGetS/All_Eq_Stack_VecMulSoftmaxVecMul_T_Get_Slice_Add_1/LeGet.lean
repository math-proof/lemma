import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.GetElem.FunctionNat.Nat.Type.Fun_True
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Def.Function.Function
import Syntax.Term.Stack
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/-- Causal attention with a variable left boundary appends one row to the previous outputs. -/
@[path]
private lemma main
  [ExpField α]
  {n r p : ℕ}
  {Q K : ℕ → Fin r → α}
  {V : ℕ → Fin p → α}
  {Z : (n : ℕ) → α ^ (n × p)}
  {a : ℕ → ℕ}
-- given
  (h₀ : a[n] ≤ n)
  (h : ∀ n, Z n = [i < n]
    (Q[(i : ℕ)] ᵥ* (K[a[(i : ℕ)]:(i : ℕ) + 1] : α ^ (_ × r))ᵀ).softmax ᵥ* (V[a[(i : ℕ)]:(i : ℕ) + 1] : α ^ (_ × p))) :
-- imply
  Z (n + 1) = (Z n).vstack
    (((Q[n] ᵥ* ((K[a[n]:n] : α ^ (_ × r)).vstack (K[n] : Fin 1 → Fin r → α))ᵀ).softmax ᵥ* (V[a[n]:n] : α ^ (_ × p)).vstack (V[n] : Fin 1 → Fin p → α) : Fin p → α) : Fin 1 → Fin p → α) := by
-- proof
  let rows {d : ℕ} (X : ℕ → Fin d → α) (t : ℕ) : α ^ (t × d) :=
    [i < t] X[(i : ℕ) + a[n]]
  have append {d : ℕ} (X : ℕ → Fin d → α) :
    rows X (n - a[n] + 1) = (rows X (n - a[n])).vstack (X[n] : Fin 1 → Fin d → α) := by
    ext i j
    if hi : i.val < n - a[n] then
      simp only [rows, Matrix.vstack, Matrix.of_apply, dite_eq_left hi]
    else
      have he : i.val + a[n] = n := by omega
      simp only [rows, Matrix.vstack, Matrix.of_apply, dite_eq_right hi, he]
  rw [h (n + 1), h n]
  ext i j
  if hi : i.val < n then
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_left hi]
  else
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_right hi]
    have he : i.val = n := by omega
    let read (t : ℕ) := (Q[n] ᵥ* (rows K t)ᵀ).softmax ᵥ* rows V t
    change ((Q[(i : ℕ)] ᵥ* (K[a[(i : ℕ)]:(i : ℕ) + 1] : α ^ (_ × r))ᵀ).softmax ᵥ* (V[a[(i : ℕ)]:(i : ℕ) + 1] : α ^ (_ × p))) j = _
    rw [he]
    change read (n + 1 - a[n]) j = _
    rw [Nat.succ_sub h₀]
    unfold read
    rw [append K, append V]
    rfl


-- created on 2026-12-30
