import Lemma.Vector.GetGetSlice.eq.Get.of.GtGet.GtProdTake.GtLength
open List Nat Vector


@[path]
private lemma main
  {s : List ℕ}
  {j : ℕ}
-- given
  (h_d : d < s.length)
  (h_j : j < s[d])
  (v : List.Vector α (s.take (d + 1)).prod)
  (i : Fin ((⟨j, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod)):
-- imply
  have := LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_d h_j
  have : i < (s.take d).prod := by
    have h_i := i.isLt
    simp_all
  have := DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_d (by grind)
  have h_d := Get.dvd.ProdTake.of.GtLength h_d
  v[j: (s.take (d + 1)).prod: s[d]].get i = v.get ⟨i * s[d] + j, LtAddMul.of.Lt.Lt_Div.Dvd h_d (by simp_all) h_j⟩ := by
-- proof
  intro h_length_slice h_i h_div h_d
  apply GetGetSlice.eq.Get.of.GtGet.GtProdTake.GtLength _ h_i h_j v

@[path]
private lemma Fun
  {s : List ℕ}
  {j : ℕ}
-- given
  (h_d : d < s.length)
  (h_j : j < s[d])
  (v : Fin (s.take (d + 1)).prod → α)
  (i : Fin ((⟨j, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod)):
-- imply
  have := LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_d h_j
  have : i < (s.take d).prod := by
    have h_i := i.isLt
    simp_all
  have := DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_d (by grind)
  have h_d := Get.dvd.ProdTake.of.GtLength h_d
  v[j: (s.take (d + 1)).prod: s[d]][i] = v ⟨i * s[d] + j, LtAddMul.of.Lt.Lt_Div.Dvd h_d (by simp_all) h_j⟩ := by
-- proof
  intro h_length_slice h_i h_div h_d
  apply GetGetSlice.eq.Get.of.GtGet.GtProdTake.GtLength.fun _ h_i h_j v


-- created on 2026-01-02
-- updated on 2026-12-08
