import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
  {f g : α → β}
-- given
  (h : ∀ a : α, f a = g a)
  (L : List.Vector α n) :
-- imply
  L.map f = L.map g := by
-- proof
  have h_eq : f = g := by
    funext i
    apply h
  rw [h_eq]

@[path, Fun]
private lemma Fun
  {f g : α → β}
-- given
  (h : ∀ a : α, f a = g a)
  (L : Fin n → α) :
-- imply
  L.map f = L.map g := by
-- proof
  have h_eq : f = g := by
    funext i
    apply h
  rw [h_eq]


-- created on 2025-05-23
-- updated on 2026-11-29
