module
public import Lemma.List.LengthSlice_Mul.eq.ProdTake.of.GtGet.GtLength
public import Lemma.List.ProdTake_Add_1.eq.MulProdTake.GtLength
open List


@[path]
private lemma simp
  {s : List ℕ}
-- given
  (h_d : s.length > d)
  (h_i : i < s[d]) :
-- imply
  (⟨i, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod = (s.take d).prod := by
-- proof
  repeat rw [ProdTake_Add_1.eq.MulProdTake.GtLength]
  .
    simp_all [LengthSlice_Mul.eq.ProdTake.of.GtGet.GtLength h_d h_i]
  .
    exact h_d

@[path]
private lemma main
  {s : List ℕ}
-- given
  (h_d : s.length > d)
  (h_i : i < s[d]) :
-- imply
  (⟨i, ((List.map Nat.cast s).take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod = (s.take d).prod := by
-- proof
  rw [ProdTakeMapCast.eq.ProdTake]
  apply simp h_d h_i


-- created on 2025-11-15
-- updated on 2026-12-31
