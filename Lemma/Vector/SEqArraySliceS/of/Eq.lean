import Lemma.Vector.SEqArraySliceS.of.SEq.Eq.Eq
open Vector


@[path]
private lemma main
  {v : List.Vector α n}
  {v' : List.Vector α n'}
-- given
  (h : v ≃ v')
  (i s : ℕ) :
-- imply
  v.array_slice i s ≃ v'.array_slice i s := by
-- proof
  apply SEqArraySliceS.of.SEq.Eq.Eq rfl rfl h

@[path]
private lemma Fun
  {v : Fin n → α}
  {v' : Fin n' → α}
-- given
  (h : Function.SEq v v')
  (i s : ℕ) :
-- imply
  Function.SEq (Function.array_slice v i s) (Function.array_slice v' i s) := by
-- proof
  simp [Function.SEq] at h ⊢
  obtain ⟨hn, hv⟩ := h
  subst hn
  exact ⟨rfl, heq_of_eq (congrArg (fun w => Function.array_slice w i s) (eq_of_heq hv))⟩


-- created on 2025-06-29
-- updated on 2026-12-06
