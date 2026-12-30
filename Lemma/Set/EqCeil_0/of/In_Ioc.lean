import Theorem.Data.Set.Sets
import Lemma.Int.EqCeil.is.Lt.et.Le
open Int


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
  {x : α}
-- given
  (h : x ∈ Ioc (-1) 0) :
-- imply
  ⌈x⌉ = 0 := by
-- proof
  let ⟨h₀, h₁⟩ := h
  apply EqCeil.of.Lt.et.Le <;>
  ·
    norm_num
    assumption


-- created on 2018-10-22
-- updated on 2026-12-30
