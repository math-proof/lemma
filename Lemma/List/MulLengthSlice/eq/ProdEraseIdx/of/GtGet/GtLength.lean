module
public import Lemma.List.LengthSlice.eq.ProdTake.of.GtGet.GtLength
public import Lemma.List.ProdEraseIdx.eq.MulProdS
open List


@[path, comm]
private lemma simp
  {s : List ℕ}
-- given
  (h_d : s.length > d)
  (h_i : i < s[d]) :
-- imply
  (⟨i, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod = (s.eraseIdx d).prod := by
-- proof
  rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_d h_i]
  rw [ProdEraseIdx.eq.MulProdS]

/--
attribute generated:
- [path](?lemma=List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength)
- [comm](?lemma=List.ProdEraseIdx.eq.MulLengthSlice.of.GtGet.GtLength)
-/
@[path, comm]
private lemma main
  {s : List ℕ}
-- given
  (h_d : s.length > d)
  (h_i : i < s[d]) :
-- imply
  (⟨i, ((List.map Nat.cast s).take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod = (s.eraseIdx d).prod := by
-- proof
  rw [ProdTakeMapCast.eq.ProdTake]
  apply simp h_d h_i


-- created on 2025-11-15
-- updated on 2026-12-10
