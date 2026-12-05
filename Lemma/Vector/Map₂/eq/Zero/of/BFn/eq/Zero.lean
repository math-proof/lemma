import Lemma.Vector.EqGet0_0
open Vector


@[path]
private lemma main
  [Zero γ] [Zero δ]
  {n : ℕ}
  {u : List.Vector β n}
-- given
  (f : β → γ → δ)
  (hf : ∀ b, f b 0 = 0) :
-- imply
  List.Vector.map₂ f u (0 : List.Vector γ n) = 0 := by
-- proof
  ext i
  rw [List.Vector.get_map₂]
  simp only [Vector.EqGet0_0.fin]
  exact hf _

@[path]
private lemma Fun
  [Zero γ] [Zero δ]
  {n : ℕ}
  {u : Fin n → β}
  {f : β → γ → δ}
-- given
  (hf : ∀ b, f b 0 = 0) :
-- imply
  u.map₂ f (0 : Fin n → γ) = 0 := by
-- proof
  funext i
  exact hf _


-- created on 2026-09-15
-- updated on 2026-12-05
