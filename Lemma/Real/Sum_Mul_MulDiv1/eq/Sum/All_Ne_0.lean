import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {π R : Fin n → ℝ}
-- given
  (h₀ : ∀ a : Fin n, π[a] ≠ 0) :
-- imply
  ∑ a : Fin n, π[a] * (1 / π[a] * R[a]) = ∑ a : Fin n, R[a] := by
-- proof
  refine Finset.sum_congr rfl ?_
  intro a _
  have hπ : π[a] ≠ 0 := h₀ a
  field_simp [hπ]

@[path]
private lemma gaussian_policy
  {n : ℕ}
  {π R : Fin n → ℝ}
-- given
  (h₀ : ∀ a : Fin n, π[a] ≠ 0) :
-- imply
  ∑ a : Fin n, π[a] * (1 / π[a] * R[a]) = ∑ a : Fin n, R[a] := by
-- proof
  refine Finset.sum_congr rfl ?_
  intro a _
  have hπ : π[a] ≠ 0 := h₀ a
  field_simp [hπ]


-- created on 2023-04-10
-- updated on 2026-12-10
