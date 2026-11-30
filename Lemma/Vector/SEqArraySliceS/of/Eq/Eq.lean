import Lemma.Vector.SEqArraySliceS.of.SEq.Eq.Eq
open Vector


@[path]
private lemma main
  {i s i' s' : ℕ}
-- given
  (h₀ : i = i')
  (h₁ : s = s')
  (v : List.Vector α n) :
-- imply
  v.array_slice i s ≃ v.array_slice i' s' := by
-- proof
  apply SEqArraySliceS.of.SEq.Eq.Eq h₀ h₁
  simp [SEq]

@[path]
private lemma Fun
  {i s i' s' : ℕ}
-- given
  (h₀ : i = i')
  (h₁ : s = s')
  (v : Fin n → α) :
-- imply
  @SEq ℕ (fun k => Fin k → α) (min s (n - i)) (min s' (n - i'))
    (v.array_slice i s) (v.array_slice i' s') := by
-- proof
  subst h₀ h₁
  simp [SEq]


-- created on 2025-05-31
-- updated on 2026-11-30
