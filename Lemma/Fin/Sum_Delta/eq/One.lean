import Def.LinearAlgebra.Matrix.Permutation
import Lemma.Nat.Delta.eq.Ite
open Nat


@[path]
private lemma main
-- given
  (i j : Fin n) :
-- imply
  ∑ x : Fin n, Bool.toNat (((x + i : Fin n) : ℕ) = (j : ℕ)) = 1 := by
-- proof
  rw [Fintype.sum_equiv i.addRight
      (fun x => Bool.toNat (((x + i : Fin n) : ℕ) = (j : ℕ)))
      (fun y => Bool.toNat ((y : ℕ) = (j : ℕ)))
      (fun _ => rfl)]
  rw [Finset.sum_eq_single j]
  · simp [Nat.Delta.eq.Ite]
  · intro y _ hy
    simp only [Nat.Delta.eq.Ite]
    exact ite_eq_right (fun hcon => hy (Fin.ext hcon))
  · intro hx
    exact False.elim (hx (Finset.mem_univ j))


-- created on 2026-09-12
-- updated on 2026-11-01
