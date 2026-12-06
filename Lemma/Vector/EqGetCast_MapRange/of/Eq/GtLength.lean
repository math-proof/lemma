import Lemma.Vector.EqGetCast_MapRange.of.Eq
open Vector


@[path]
private lemma main
-- given
  (h₀ : i < n)
  (h₁ : n = n')
  (f : Fin n → α) :
-- imply
  (cast (congrArg (List.Vector α) h₁) ((List.Vector.range n).map f))[i] = f ⟨i, h₀⟩ := by
-- proof
  have := EqGetCast_MapRange.of.Eq h₁ f ⟨i, h₀⟩
  simp_all

@[path]
private lemma Fun
-- given
  (h₀ : i < n)
  (h₁ : n = n')
  (f : Fin n → α) :
-- imply
  (cast (congrArg (fun n => Fin n → α) h₁) ((Function.range n).map f))[i] = f ⟨i, h₀⟩ := by
-- proof
  have := EqGetCast_MapRange.of.Eq.fun h₁ f ⟨i, h₀⟩
  simp_all


-- created on 2025-07-06
-- updated on 2026-12-06
