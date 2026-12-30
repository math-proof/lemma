import Lemma.Int.GeFloor.is.Ge
import Lemma.Int.LeCeil.is.Le
import Lemma.Set.In_Icc.is.Le.et.Le
open Set Int


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
  {x a b d : ℤ}
-- given
  (h_d : d > 0)
  (h : d * x ∈ Icc a b) :
-- imply
  x ∈ Icc ⌈(a / d : α)⌉ (⌊(b / d : α)⌋) := by
-- proof
  obtain ⟨h_ge, h_dx_le_b⟩ := Le.et.Le.of.In_Icc h
  have hd' : (0 : α) < d := by exact_mod_cast h_d
  apply In_Icc.of.Le.et.Le
  ·
    apply LeCeil.of.Le
    rw [div_le_iff₀ hd']
    exact_mod_cast (by simpa [mul_comm] using h_ge)
  ·
    apply GeFloor.of.Ge
    rw [ge_iff_le, le_div_iff₀ hd']
    exact_mod_cast (by simpa [mul_comm] using h_dx_le_b)


-- created on 2018-05-24
-- updated on 2026-12-30
