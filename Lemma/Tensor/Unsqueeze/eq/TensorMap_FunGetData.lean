import Lemma.Tensor.DataUnsqueeze.eq.Map_FunGetData
import Lemma.Tensor.Eq.is.EqDataS
open List Tensor


@[path]
private lemma main
  {s : List ℕ}
-- given
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  X.unsqueeze d = ⟨(List.Vector.range (s.insertIdx d 1).prod).map fun i => X.data[cast (congrArg Fin (ProdInsertIdx.eq.Prod s d)) i]⟩ := by
-- proof
  apply Eq.of.EqDataS
  simp
  apply DataUnsqueeze.eq.Map_FunGetData

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  X.unsqueeze d = ⟨fun i : Fin (s.insertIdx d 1).prod =>
    X.data (cast (congrArg Fin (ProdInsertIdx.eq.Prod s d)) i)⟩ := by
-- proof
  apply congrArg NDArray.mk
  funext i
  have hp := ProdInsertIdx.eq.Prod s d
  have hi : i.val < s.prod := hp ▸ i.isLt
  split
  · omega
  ·
    congr 1
    rw [Nat.Cast.eq.Fin.of.Lt.Eq hp hi]
    apply Fin.ext
    simp [Nat.mod_eq_of_lt hi]


-- created on 2025-11-30
-- updated on 2026-12-20
