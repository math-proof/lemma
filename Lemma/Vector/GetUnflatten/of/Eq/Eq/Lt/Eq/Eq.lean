import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.Vector.SEqArraySliceS.of.SEq.Eq.Eq
import Lemma.Nat.EqMin.of.Le
import Instance.HEqual.FunctionFin.FunctionFin
open Vector Bool Nat


@[path]
private lemma main
  {v : List.Vector α (m * n)}
  {v' : List.Vector α (m' * n')}
  {i i' : ℕ}
-- given
  (h₀ : m = m')
  (h₁ : n = n')
  (h₂ : i < m)
  (h₃ : i = i')
  (h₄ : v ≃ v') :
-- imply
  v.unflatten[i] ≃ v'.unflatten[i'] := by
-- proof
  subst h₀ h₁ h₃
  unfold List.Vector.unflatten
  repeat rw [EqGetMapRange.of.Lt h₂]
  simp
  apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
  repeat {
    rw [EqMin.of.Le]
    apply Le_SubMulS.of.Lt
    simp_all
  }
  ·
    apply SEqArraySliceS.of.SEq.Eq.Eq
    all_goals first | rfl | apply h₄

@[path]
private lemma Fun
  {v : Fin (m * n) → α}
  {v' : Fin (m' * n') → α}
  {i i' : ℕ}
-- given
  (h₀ : m = m')
  (h₁ : n = n')
  (h₂ : i < m)
  (h₃ : i = i')
  (h₄ : v ＝ v') :
-- imply
  v.unflatten[i] ＝ v'.unflatten[i'] := by
-- proof
  subst h₀ h₁ h₃
  have hvv' : v = v' := eq_of_heq h₄.right
  subst v'
  let i_fin : Fin m := ⟨i, h₂⟩
  change v.unflatten[i_fin] ＝ v.unflatten[i_fin]
  exact ⟨rfl, HEq.rfl⟩


-- created on 2025-07-15
-- updated on 2026-12-07
