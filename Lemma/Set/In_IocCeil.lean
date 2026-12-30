import Def.Tactic.Logic.Part4
import Lemma.Int.EqCeil.is.Lt.et.Le
import Lemma.Set.In_Ioc.is.Lt.Le
open Set Int


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
-- given
  (x : α) :
-- imply
  x ∈ Ioc (⌈x⌉ - 1 : α) (⌈x⌉ : α) := by
-- proof
  denote h_d : d = ⌈x⌉
  have := Lt.Le.of.EqCeil h_d.symm
  let ⟨h₀, h₁⟩ := this
  rw [h_d] at h₀ h₁
  apply In_Ioc.of.Lt.Le h₀ h₁


-- created on 2025-03-30
