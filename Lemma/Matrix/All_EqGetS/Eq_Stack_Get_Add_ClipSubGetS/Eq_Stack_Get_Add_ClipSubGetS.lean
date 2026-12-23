import Lemma.Int.Add_Clip_Neg.lt.AddMul2_1
import Def.Order.Miscellaneous
import Instance.Coe.Int.Nat
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetGet_Slice.eq.Get_Add
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
open Int List Vector
open scoped Matrix


private lemma get_shifted
  {l n k : ℕ}
  {q p : Fin n}
  {j : Fin l}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → α}
  {V : α ^ [n, n]}
  {V' : α ^ [n, l]}
-- given
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < l]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (j + (i + 1 - l : ℕ))]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_p : p.val = j.val + (q.val + 1 - l)) :
-- imply
  V[q] p = V'[q] j := by
-- proof
  have get : V'[q] j = V[q] ⟨(n - 1) ⊓ (j.val + (q.val + 1 - l)), by omega⟩ := by
    rw [h_V', h_V]
    rfl
  rw [get]
  apply congrArg V[q]
  apply Fin.ext
  simp only
  rw [← h_p]
  omega

@[path]
private lemma main
  [NeZero (l : ℕ)]
  {n k : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → α}
  {V : α ^ [n, n]}
  {V' : α ^ [n, l]}
-- given
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < l]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (j + (i + 1 - l : ℕ))]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)) :
-- imply
  have : ∀ i : Fin (n - l), Fact (Slice.length ⟨((i + 1 : ℕ) : ℤ), ((i + l + 1 : ℕ) : ℤ), 1⟩ n = l) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  ∀ i : Fin (n - l),
    ((V[(i : ℕ) + l]'(by omega))[(i + 1 : ℕ):(i + l + 1 : ℕ)] : Fin l → α) =
      V'[(i : ℕ) + l]'(by omega) := by
-- proof
  intro h i
  funext j
  rw [GetCast.eq.Get.of.Eq.fun (h i).out, GetGet_Slice.eq.Get_Add.fun]
  apply get_shifted h_V h_V'
  simp only [Fin.val_cast]
  omega

@[path]
private lemma tf
  [NeZero (l : ℕ)]
  {n k : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → α}
  {V : α ^ [n, n]}
  {V' : α ^ [n, l]}
-- given
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < l]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (j + (i + 1 - l : ℕ))]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)) :
-- imply
  have : ∀ i : Fin (n + 1 - l), Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i + l : ℕ) : ℤ), 1⟩ n = l) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  ∀ i : Fin (n + 1 - l),
    ((V[(i : ℕ) + l - 1]'(by have := NeZero.pos l; omega))[(i : ℕ):(i + l : ℕ)] : Fin l → α) =
      V'[(i : ℕ) + l - 1]'(by have := NeZero.pos l; omega) := by
-- proof
  intro h i
  funext j
  rw [GetCast.eq.Get.of.Eq.fun (h i).out, GetGet_Slice.eq.Get_Add.fun]
  apply get_shifted h_V h_V'
  simp only [Fin.val_cast]
  have := NeZero.pos l
  omega


-- created on 2022-03-29
-- updated on 2026-12-22
