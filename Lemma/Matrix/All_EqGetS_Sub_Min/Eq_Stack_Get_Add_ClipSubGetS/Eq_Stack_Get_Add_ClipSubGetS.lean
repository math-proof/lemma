import Lemma.Int.Add_Clip_Neg.lt.AddMul2_1
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetGet_Slice.eq.Get_Add
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
open Int List Vector
open scoped Matrix


/--
On the last rows of an upper-triangular relative-distance band, the full
clipped table and the compact table store the same suffix. Each compact
entry looks up the clipped signed distance from the current position, with
the column index saturating at the last position.
-/
@[path]
private lemma main
  {n u k : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → α}
  {V : α ^ (n × n)}
  {V' : α ^ (n × u ⊓ n)}
-- given
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < u ⊓ n]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (i + j : ℕ)]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)) :
-- imply
  have : ∀ i : Fin (u ⊓ n), Fact ((i : ℕ) + n - u ⊓ n < n) := fun i => ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin (u ⊓ n), Fact (Slice.length ⟨(((i : ℕ) + n - u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n = u ⊓ n - i) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin (u ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((u ⊓ n - i : ℕ) : ℤ), 1⟩ (u ⊓ n) = u ⊓ n - i) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by have := i.isLt; omega⟩
  ∀ i : Fin (u ⊓ n),
    ((V[(i : ℕ) + n - u ⊓ n]'(by have := i.isLt; omega))[((i : ℕ) + n - u ⊓ n : ℕ):(n : ℕ)] : Fin (u ⊓ n - i) → α) =
      ((V'[(i : ℕ) + n - u ⊓ n]'(by have := i.isLt; omega))[:(u ⊓ n - i : ℕ)] : Fin (u ⊓ n - i) → α) := by
-- proof
  intro hrow hVs hV's i
  funext j
  let q : Fin n := ⟨(i : ℕ) + n - u ⊓ n, by have := i.isLt; omega⟩
  rw [GetCast.eq.Get.of.Eq.fun (hVs i).out, GetCast.eq.Get.of.Eq.fun (hV's i).out]
  rw [GetGet_Slice.eq.Get_Add.fun]
  erw [GetGet_Slice.eq.Get_Add.fun (a := 0) (b := u ⊓ n - i)]
  have get (p : Fin (u ⊓ n)) : V'[q] p = V[q] ⟨(n - 1) ⊓ (q.val + p.val), by omega⟩ := by
    rw [h_V', h_V]
    rfl
  change V[q] _ = V'[q] _
  rw [get]
  apply congrArg V[q]
  apply Fin.ext
  simp only [Fin.val_cast, q]
  omega


-- created on 2022-03-30
-- updated on 2026-12-24
