import Lemma.Vector.GetUnflatten.of.Eq.Eq.Lt.Eq.Eq
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


@[path]
private lemma main
  {v : List.Vector α (m * n)}
  {v' : List.Vector α (m' * n')}
  {i : ℕ}
-- given
  (h₀ : m = m')
  (h₁ : n = n')
  (h₂ : i < m)
  (h₃ : v ≃ v') :
-- imply
  v.unflatten[i] ≃ v'.unflatten[i] := by
-- proof
  apply GetUnflatten.of.Eq.Eq.Lt.Eq.Eq (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) (h₃ := rfl) (h₄ := h₃)

@[path]
private lemma Fun
  {v : Fin (m * n) → α}
  {v' : Fin (m' * n') → α}
  {i : ℕ}
-- given
  (h₀ : m = m')
  (h₁ : n = n')
  (h₂ : i < m)
  (h₃ : v ＝ v') :
-- imply
  v.unflatten[i] ＝ v'.unflatten[i] := by
-- proof
  apply GetUnflatten.of.Eq.Eq.Lt.Eq.Eq.fun
    (h₀ := h₀) (h₁ := h₁) (h₂ := h₂)
    (h₃ := rfl) (h₄ := h₃)


-- created on 2025-07-15
-- updated on 2026-12-07
