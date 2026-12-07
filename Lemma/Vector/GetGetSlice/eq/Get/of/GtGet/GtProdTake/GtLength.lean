import Lemma.List.ProdTake.eq.DivProdTake.of.Ne_0.GtLength
import Lemma.List.LengthSlice.eq.ProdTake.of.GtGet.GtLength
import Lemma.List.Get.dvd.ProdTake.of.GtLength
import Lemma.Vector.GetGetSlice.eq.Get.of.Lt.Lt.Dvd
open List Nat Vector


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h_d : d < s.length)
  (h_i : i < (s.take d).prod)
  (h_j : j < s[d])
  (v : List.Vector α (s.take (d + 1)).prod) :
-- imply
  have h_length_slice := LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_d h_j
  have h_div := List.DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_d (by grind)
  have h_d := Get.dvd.ProdTake.of.GtLength h_d
  v[j : (s.take (d + 1)).prod : s[d]].get ⟨i, by rwa [h_length_slice]⟩ = v.get ⟨i * s[d] + j, LtAddMul.of.Lt.Lt_Div.Dvd h_d (by rwa [h_div]) h_j⟩ := by
-- proof
  intro h_length_slice h_div h_d
  apply GetGetSlice.eq.Get.of.Lt.Lt.Dvd h_d _ h_j v
  simpa only [h_div] using h_i

@[path]
private lemma Fun
  {s : List ℕ}
-- given
  (h_d : d < s.length)
  (h_i : i < (s.take d).prod)
  (h_j : j < s[d])
  (v : Fin (s.take (d + 1)).prod → α) :
-- imply
  have h_length_slice := LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_d h_j
  have h_div := List.DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_d (by grind)
  have h_d := Get.dvd.ProdTake.of.GtLength h_d
  v[j : (s.take (d + 1)).prod : s[d]] ⟨i, by rwa [h_length_slice]⟩ =
    v ⟨i * s[d] + j, LtAddMul.of.Lt.Lt_Div.Dvd h_d (by rwa [h_div]) h_j⟩ := by
-- proof
  intro h_length_slice h_div h_d
  apply GetGetSlice.eq.Get.of.Lt.Lt.Dvd.fun h_d _ h_j v
  simpa only [h_div] using h_i


-- created on 2026-01-02
-- updated on 2026-12-07
