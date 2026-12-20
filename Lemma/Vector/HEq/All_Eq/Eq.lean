import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt


@[path]
private lemma main
  {f : Fin n → β}
  {g : Fin m → β}
-- given
  (h₀ : n = m)
  (h₁ : ∀ i : Fin n, f[i] = g ⟨i, by simp_all [← h₀]⟩) :
-- imply
  f ≍ g := by
-- proof
  cases h₀
  exact heq_of_eq (funext fun i => by simpa [GetElem.getElem, Fin.eta] using h₁ i)


-- created on 2025-12-30
-- updated on 2026-12-20
