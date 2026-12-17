import Instance.Data.Vector.Vector
import Lemma.Nat.Eq.Eq.UFn
import Lemma.List.LengthFlatten.eq.SumMapLength
import Lemma.List.MapMap.eq.Map_Comp
open List Bool Nat


@[path]
private lemma main
  {a b : List (List.Vector α n)}
-- given
  (h₀ : n > 0)
  (h₁ : (a.map List.Vector.toList).flatten = (b.map List.Vector.toList).flatten) :
-- imply
  a.length = b.length := by
-- proof
  have h_length := Eq.Eq.UFn h₁ List.length
  repeat rw [LengthFlatten.eq.SumMapLength, MapMap.eq.Map_Comp] at h_length
  have h_comp : (List.length ∘ List.Vector.toList : List.Vector α n → ℕ) = (List.Vector.length : List.Vector α n → ℕ) := by
    ext x
    simp [List.Vector.toList]
  simp [h_comp] at h_length
  obtain h_Or | h_Eq_0 := h_length
  ·
    assumption
  ·
    rw [h_Eq_0] at h₀
    contradiction

@[path]
private lemma Fun
  {a b : List (Fin n → α)}
-- given
  (h₀ : n > 0)
  (h₁ : (a.map Function.val).flatten = (b.map Function.val).flatten) :
-- imply
  a.length = b.length := by
-- proof
  have h_comp : (List.length ∘ Function.val : (Fin n → α) → ℕ) = Function.length := by
    ext x
    simp [Function.val, Function.length, List.length_ofFn]
  have hlen (l : List (Fin n → α)) : (l.map Function.val).flatten.length = l.length * n := by
    rw [LengthFlatten.eq.SumMapLength, List.map_map, h_comp]
    rw [show Function.length = (fun _ : Fin n → α => n) by funext x; simp [Function.length]]
    simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  have hL := hlen a
  have hR := hlen b
  rw [h₁] at hL
  rw [hL] at hR
  exact Nat.mul_right_cancel h₀ hR


-- created on 2025-05-11
-- updated on 2026-12-15
