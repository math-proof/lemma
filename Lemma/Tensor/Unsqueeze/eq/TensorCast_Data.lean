import Def.Data.Tensor.Unsqueeze
import Lemma.Vector.ValCast.eq.Val.of.Eq
open List Vector


@[path]
private lemma main
  {s : List ℕ}
-- given
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  X.unsqueeze d = ⟨cast (congrArg (List.Vector α) ((ProdInsertIdx.eq.Prod s d).symm)) X.data⟩ := by
-- proof
  apply congrArg Tensor.mk
  apply Subtype.ext
  have h_dvd : s.prod ∣ (s.insertIdx d 1).prod := by rw [ProdInsertIdx.eq.Prod]
  change (cast (congrArg (List.Vector α) (Nat.EqMulDiv.of.Dvd h_dvd))
    (X.data.repeat ((s.insertIdx d 1).prod / s.prod))).val =
    (cast (congrArg (List.Vector α) (ProdInsertIdx.eq.Prod s d).symm) X.data).val
  rw [ValCast.eq.Val.of.Eq (Nat.EqMulDiv.of.Dvd h_dvd),
    ValCast.eq.Val.of.Eq (ProdInsertIdx.eq.Prod s d).symm, ProdInsertIdx.eq.Prod]
  change ((List.replicate (s.prod / s.prod) X.data).map List.Vector.toList).flatten = X.data.val
  rw [List.map_replicate]
  if h : s.prod = 0 then
    have h_nil : X.data.val = [] := List.length_eq_zero_iff.mp (X.data.property.trans h)
    simp [h, h_nil]
  else
    simp [Nat.div_self (Nat.pos_of_ne_zero h)]
    rfl

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  X.unsqueeze d = ⟨cast (congrArg (fun n => Fin n → α) ((ProdInsertIdx.eq.Prod s d).symm)) X.data⟩ := by
-- proof
  apply congrArg NDArray.mk
  funext i
  have hp : (s.insertIdx d 1).prod = s.prod := ProdInsertIdx.eq.Prod s d
  have hi : i.val < s.prod := hp ▸ i.isLt
  have hcast : ∀ {n m : ℕ} (h : n = m) (v : Fin n → α) (j : Fin m),
      cast (congrArg (fun n => Fin n → α) h) v j = v[Fin.cast h.symm j] := by
    intro n m h
    subst h
    intro v j
    rfl
  rw [hcast hp.symm X.data i]
  if h0 : s.prod = 0 then
    omega
  else
    simp [h0, Nat.mod_eq_of_lt hi]


-- created on 2026-07-10
-- updated on 2026-12-11
