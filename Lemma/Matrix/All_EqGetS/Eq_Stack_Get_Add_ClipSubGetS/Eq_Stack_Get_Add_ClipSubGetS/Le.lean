import Lemma.Int.Add_Clip_Neg.lt.AddMul2_1
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetGet_Slice.eq.Get_Add
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
open Int List Vector
open scoped Matrix


@[path]
private lemma main
  {n l k : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → α}
  {V : α ^ (n × n)}
  {V' : α ^ (n × l)}
-- given
  (h_l : l ≤ n)
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < l]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (j + (i + 1 - l : ℕ))]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)) :
-- imply
  have : ∀ i : Fin l, Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ n = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin l, Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ l = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  ∀ i : Fin l,
    (V[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → α) =
      (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → α) := by
-- proof
  intro h₁ h₂ i
  funext j
  rw [GetCast.eq.Get.of.Eq.fun (h₁ i).out, GetCast.eq.Get.of.Eq.fun (h₂ i).out]
  erw [GetGet_Slice.eq.Get_Add.fun (a := 0) (b := i.val + 1),
    GetGet_Slice.eq.Get_Add.fun (a := 0) (b := i.val + 1)]
  let q : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt h_l⟩
  have get (p : Fin l) : V'[q] p = V[q] ⟨(n - 1) ⊓ (p.val + (q.val + 1 - l)), by omega⟩ := by
    rw [h_V', h_V]
    rfl
  change V[q] _ = V'[q] _
  rw [get]
  apply congrArg V[q]
  apply Fin.ext
  simp only [q, Fin.val_cast]
  omega

@[path]
private lemma tf
  {n l k : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → α}
  {V : α ^ (n × n)}
  {V' : α ^ (n × l)}
-- given
  (h_l : l ≤ n)
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < l]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (j + (i + 1 - l : ℕ))]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)) :
-- imply
  have : ∀ i : Fin (l - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ n = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (l - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ l = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  ∀ i : Fin (l - 1),
    (V[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → α) =
      (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → α) := by
-- proof
  intro h₁ h₂ i
  exact main h_l h_V h_V' ⟨i.val, by omega⟩


-- created on 2022-03-17
-- updated on 2026-12-22
