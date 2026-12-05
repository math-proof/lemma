import Def.Data.Vector.Basic
import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Instance.Data.Vector.Vector


@[path]
private lemma main
  {v : List.Vector α n}
  {v' : List.Vector α n'}
  {i s i' s' : ℕ}
-- given
  (h₀ : i = i')
  (h₁ : s = s')
  (h₂ : v ≃ v') :
-- imply
  v.array_slice i s ≃ v'.array_slice i' s' := by
-- proof
  subst h₀ h₁
  simp [SEq] at h₂ ⊢
  aesop

@[path]
private lemma Fun
  {v : Fin n → α}
  {v' : Fin n' → α}
  {i s i' s' : ℕ}
-- given
  (h₀ : i = i')
  (h₁ : s = s')
  (h₂ : @SEq ℕ (fun k => Fin k → α) n n' v v') :
-- imply
  @SEq ℕ (fun k => Fin k → α) (min s (n - i)) (min s' (n' - i'))
    (Function.array_slice v i s) (Function.array_slice v' i' s') := by
-- proof
  subst h₀ h₁
  simp [SEq] at h₂ ⊢
  aesop


-- created on 2025-05-31
-- updated on 2026-11-30
