import Theorem.Nat.LtAdd.of.Lt_Sub
import Lemma.Vector.GetIndices.eq.Add.of.Lt
open List Nat Vector


/--
attribute generated:
- [path](?lemma=Vector.GetGetSlice.eq.Get_Add.of.GtSub)
- [fin](?lemma=Vector.GetGetSlice.eq.Get_Add.of.GtSub.fin)
-/
@[path, fin]
private lemma main
  {n j i : ℕ}
-- given
  (h_i : i < n - j)
  (v : List.Vector α n) :
-- imply
  v[j : n][i]'(by grind [EqLengthSlice.coe (n - j) j]) = v[j + i]'(LtAdd.of.Lt_Sub.left h_i) := by
-- proof
  obtain ⟨m, rfl⟩ : ∃ m, n = m + j := ⟨n - j, by omega⟩
  unfold List.Vector.getSlice
  simp [GetElem.getElem]
  apply congrArg
  simp [List.Vector.length]
  have := GetIndices.eq.Add.of.Lt.fin (j := j) (n := m) (i := i) (by simpa [EqLengthSlice] using h_i)
  grind

@[path, Fun]
private lemma Fun
  {n j i : ℕ}
-- given
  (h_i : i < n - j)
  (v : Fin n → α) :
-- imply
  v[j : n][i]'(by grind [EqLengthSlice.coe (n - j) j]) = v[j + i]'(LtAdd.of.Lt_Sub.left h_i) := by
-- proof
  obtain ⟨m, rfl⟩ : ∃ m, n = m + j := ⟨n - j, by omega⟩
  have h_len_bound : i < (⟨↑j, ↑(m + j), 1⟩ : Slice).length (m + j) := by simpa [EqLengthSlice] using h_i
  let s : Slice := ⟨↑j, ↑(m + j), 1⟩
  unfold Function.getSliceFin
  simp [GetElem.getElem]
  apply congrArg
  have h_main : ↑(s.indices (m + j))[i] = i + j :=
    GetIndices.eq.Add.of.Lt.fun (j := j) (n := m) (i := i) (by simpa [EqLengthSlice] using h_i)
  have h_val1 : ((s.indices (m + j))[i]'(h_len_bound)).val = i + j := by exact_mod_cast h_main
  have h_eq2 : (i + j) = (j + i) := by omega
  apply Fin.eq_mk_iff_val_eq.mpr
  exact Eq.trans h_val1 h_eq2


-- created on 2026-08-09
-- updated on 2026-12-03
