import Lemma.Int.Add_Clip_Neg.lt.AddMul2_1
import Instance.Coe.Int.Nat
import Instance.CoeDep.FunctionFin.Type.FunctionFin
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
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < l]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (j + (i + 1 - l : ℕ))]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (i : Fin n) :
-- imply
  have : Fact (Slice.length ⟨((i + 1 - l ⊓ (i + 1) : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ n = l ⊓ (i + 1)) := by
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((l ⊓ (i + 1) : ℕ) : ℤ), 1⟩ l = l ⊓ (i + 1)) := by
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  (V[i, (i + 1 - l ⊓ (i + 1) : ℕ):(i + 1 : ℕ)] : Fin (l ⊓ (i + 1)) → α) =
    (V'[i, :(l ⊓ (i + 1) : ℕ)] : Fin (l ⊓ (i + 1)) → α) := by
-- proof
  intro h₁ h₂
  funext j
  rw [GetCast.eq.Get.of.Eq.fun h₁.out, GetCast.eq.Get.of.Eq.fun h₂.out]
  rw [GetGet_Slice.eq.Get_Add.fun]
  erw [GetGet_Slice.eq.Get_Add.fun (a := 0) (b := l ⊓ (i + 1))]
  have get (p : Fin l) : V'[i] p = V[i] ⟨(n - 1) ⊓ (p.val + (i.val + 1 - l)), by omega⟩ := by
    rw [h_V', h_V]
    rfl
  rw [get]
  apply congrArg V[i]
  apply Fin.ext
  simp only [Fin.val_cast]
  omega

@[path]
private lemma upper_triangle
  {n u k : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → α}
  {V : α ^ (n × n)}
  {V' : α ^ (n × u)}
-- given
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < u]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (i + j : ℕ)]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (i : Fin n) :
-- imply
  have : Fact (Slice.length ⟨((i : ℕ) : ℤ), ((n ⊓ (i + u) : ℕ) : ℤ), 1⟩ n = n ⊓ (i + u) - i) := by
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((n ⊓ (i + u) - i : ℕ) : ℤ), 1⟩ u = n ⊓ (i + u) - i) := by
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  (V[i, (i : ℕ):(n ⊓ (i + u) : ℕ)] : Fin (n ⊓ (i + u) - i) → α) =
    (V'[i, :(n ⊓ (i + u) - i : ℕ)] : Fin (n ⊓ (i + u) - i) → α) := by
-- proof
  intro h₁ h₂
  funext j
  rw [GetCast.eq.Get.of.Eq.fun h₁.out, GetCast.eq.Get.of.Eq.fun h₂.out]
  rw [GetGet_Slice.eq.Get_Add.fun]
  erw [GetGet_Slice.eq.Get_Add.fun (a := 0) (b := n ⊓ (i + u) - i)]
  have get (p : Fin u) : V'[i] p = V[i] ⟨(n - 1) ⊓ (i.val + p.val), by omega⟩ := by
    rw [h_V', h_V]
    rfl
  rw [get]
  apply congrArg V[i]
  apply Fin.ext
  simp only [Fin.val_cast]
  omega


-- created on 2022-03-17
-- updated on 2026-12-22
