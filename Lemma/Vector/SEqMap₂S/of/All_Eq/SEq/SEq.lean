import Def.Data.Vector.Basic
import Lemma.Bool.SEq.is.Eq
import Lemma.Vector.Eq.is.All_EqGetS
open Bool Vector


@[path]
private lemma main
  {a : List.Vector α n}
  {a' : List.Vector α n'}
  {b : List.Vector β n}
  {b' : List.Vector β n'}
  {f f' : α → β → γ}
-- given
  (h_a : a ≃ a')
  (h_b : b ≃ b')
  (h : ∀ i, f (a.get i) (b.get i) = f' (a'.get ⟨i, by rw [← h_a.left]; grind⟩) (b'.get ⟨i, by rw [← h_b.left]; grind⟩)) :
-- imply
  List.Vector.map₂ f a b ≃ List.Vector.map₂ f' a' b' := by
-- proof
  have h_n : n = n' := h_a.left
  subst h_n
  have h_a := Eq.of.SEq h_a
  have h_b := Eq.of.SEq h_b
  subst h_a h_b
  apply SEq.of.Eq
  apply Eq.of.All_EqGetS.fin
  intro i
  simp
  apply h

@[path]
private lemma Fun
  {a : Fin n → α}
  {a' : Fin n' → α}
  {b : Fin n → β}
  {b' : Fin n' → β}
  {f f' : α → β → γ}
-- given
  (h_a : SEq (Vector := fun k => Fin k → α) a a')
  (h_b : SEq (Vector := fun k => Fin k → β) b b')
  (h : ∀ i, f a[i] b[i] = f' a'[Fin.cast h_a.left i] b'[Fin.cast h_b.left i]) :
-- imply
  SEq (Vector := fun k => Fin k → γ) (Function.map₂ a f b) (Function.map₂ a' f' b') := by
-- proof
  have h_n : n = n' := h_a.left
  subst h_n
  have h_a := Eq.of.SEq h_a
  have h_b := Eq.of.SEq h_b
  subst h_a h_b
  apply SEq.of.Eq
  funext i
  simpa [Function.map₂, Fin.cast] using h i


-- created on 2026-01-11
-- updated on 2026-12-24
