import Def.Type.Type
import Def.Function.Function
import Syntax.LinearAlgebra.Matrix.Pow
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Instance.Analysis.SpecialFunctions.Exponential
import Lemma.List.LengthSlice.eq.SubMin
open List
open scoped Matrix


/-- Every positive-width attention window contains its query position, so its exponential sum is positive. -/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n])
  (i : Fin n) :
-- imply
  0 < A[i, relu (i + 1 - l): n ⊓ (i + u)].exp.sum := by
-- proof
  rw [Function.sum, finsum_eq_sum_of_fintype]
  refine Finset.sum_pos (fun _ _ => Real.exp_pos _) ?_
  rw [Finset.univ_nonempty_iff]
  refine ⟨⟨0, ?_⟩⟩
  have hs : (⟨relu ((i : ℤ) + 1 - (l : ℤ)), (n : ℤ) ⊓ ((i : ℤ) + (u : ℤ)), 1⟩ : Slice) =
      ⟨((i.val + 1 - l : ℕ) : ℤ), ((n ⊓ (i.val + u) : ℕ) : ℤ), 1⟩ := by
    unfold relu
    rw [Nat.cast_min, Nat.cast_add]
    grind
  rw [hs, LengthSlice.eq.SubMin]
  simp
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hi := i.isLt
  omega


-- created on 2026-12-18
