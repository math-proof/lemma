import Lemma.Bool.SEq.is.Eq
import Lemma.Fin.EqCastCongrArgFin.Eq
import Lemma.Vector.SEq.SEq.SEq
import Lemma.Nat.HEq.Eq_Cast
open Bool Fin Nat Vector


@[path]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α n'}
-- given
  (h₀ : n = n')
  (h₁ : b = cast (by rw [h₀]) a) :
-- imply
  b ≃ a := by
-- proof
  constructor
  .
    simp_all
  .
    apply HEq.Eq_Cast h₁

@[path]
private lemma Fun
  {a : Fin n → α}
  {b : Fin n' → α}
-- given
  (h₀ : n = n')
  (h₁ : b = cast (by rw [h₀]) a) :
-- imply
  @SEq ℕ (fun k => Fin k → α) n' n b a := by
-- proof
  constructor
  .
    simp_all
  .
    apply HEq.Eq_Cast h₁


-- created on 2025-07-07
-- updated on 2026-12-15
