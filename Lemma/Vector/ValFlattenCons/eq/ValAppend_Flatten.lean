import Def.Data.Vector.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector


@[path]
private lemma main
-- given
  (head : List.Vector α n)
  (tail : List.Vector (List.Vector α n) m) :
-- imply
  (head ::ᵥ tail).flatten.val = (head ++ tail.flatten).val := by
-- proof
  simp [List.Vector.flatten, HAppend.hAppend]
  simp [List.Vector.toList]
  simp [Append.append]
  let ⟨head, _⟩ := head
  simp

@[path]
private lemma Fun
-- given
  (head : Fin n → α)
  (tail : Fin m → (Fin n → α)) :
-- imply
  (Function.cons head tail).flatten.val = head.val ++ tail.flatten.val := by
-- proof
  have h_fin : ∀ (M : ℕ) (i : Fin M) (j : Fin n),
      (⟨↑i * n + ↑j, by
        have := j.isLt
        have := i.isLt
        nlinarith⟩ : Fin (M * n)) = finProdFinEquiv (i, j) := by
    intro M i j
    apply Fin.ext
    simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  have claim : ∀ {M : ℕ} (v : Fin M → Fin n → α),
      v.flatten.val = (List.ofFn fun i : Fin M => v[i].val).flatten := by
    intro M v
    simp only [Function.val]
    rw [List.ofFn_mul]
    congr 1
    rw [List.ofFn_inj]
    funext i
    rw [List.ofFn_inj]
    funext j
    have hk : finProdFinEquiv.symm (⟨↑i * n + ↑j, by
        have := j.isLt
        have := i.isLt
        nlinarith⟩ : Fin (M * n)) = (i, j) := by
      rw [h_fin M i j, Equiv.symm_apply_apply]
    simp only [Function.flatten]
    rw [hk]
    rfl
  rw [claim (Function.cons head tail)]
  have hsplit : List.ofFn (fun i : Fin (m + 1) => Function.val (Function.cons head tail)[i]) =
      head.val :: List.ofFn (fun i : Fin m => tail[i].val) := by
    rw [List.ofFn_succ]
    rfl
  rw [hsplit, List.flatten_cons, ← claim tail]


-- created on 2025-05-08
-- updated on 2026-11-30
