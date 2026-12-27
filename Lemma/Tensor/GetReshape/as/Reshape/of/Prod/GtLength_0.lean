import Def.Tactic.Attr.NDArrayFin
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.EqProd_0.is.In0
import Lemma.List.TailAppend.eq.AppendTail.of.Ne_Nil
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetRepeat.eq.Get_Mod
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool List Nat Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.GetReshape.as.Reshape.of.Prod.GtLength_0)
- [fin](?lemma=Tensor.GetReshape.as.Reshape.of.Prod.GtLength_0.fin)
- [cast](?lemma=Tensor.GetReshape.eq.Cast_Reshape.of.Prod.GtLength_0)
- [cast.fin](?lemma=Tensor.GetReshape.eq.Cast_Reshape.of.Prod.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  {s s' b : List ℕ}
-- given
  (h : b.length > 0)
  (h_s : s.prod = s'.prod)
  (X : Tensor α s)
  (i : Fin b[0]) :
-- imply
  (X.reshape (b ++ s') (by simp [h_s]))[i]'(by rw [Length.eq.Get_0.of.GtLength_0 (by grind)]; grind) ≃ X.reshape (b.tail ++ s') (by simp [h_s]) := by
-- proof
  simp only [GetElem.getElem]
  unfold Tensor.reshape
  apply SEq.of.SEqDataS.Eq
  ·
    grind
  ·
    simp
    rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨i, by grind⟩)]
    ·
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      ·
        simp
      ·
        simp [h_s]
        if h_0 : 0 ∈ s then
          right
          rw [List.EqProd_0.of.In0 h_0] at h_s
          apply List.In0.of.EqProd_0 h_s.symm
        else
          left
          rw [EqDivMul.of.Ne_0]
          have := List.NeProd_0.of.NotIn0 h_0
          rwa [h_s] at this
      ·
        simp
        have h_bz : b ≠ [] := by grind
        apply SEq.of.All_EqGetS.Eq.fin
        ·
          intro j
          rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          simp [TailAppend.eq.AppendTail.of.Ne_Nil h_bz]
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            simp
            repeat rw [GetRepeat.eq.Get_Mod.fin]
            simp [Mul_Mul.eq.MulMul]
            simp [h_s]
          ·
            simp [h_s]
            if h_0 : 0 ∈ s then
              right
              rw [List.EqProd_0.of.In0 h_0] at h_s
              apply List.In0.of.EqProd_0 h_s.symm
            else
              left
              rw [EqDivMul.of.Ne_0]
              have := List.NeProd_0.of.NotIn0 h_0
              rwa [h_s] at this
        ·
          simp
          if h_0 : 0 ∈ s then
            have h_0 := EqProd_0.of.In0 h_0
            simp [h_0]
            rw [TailAppend.eq.AppendTail.of.Ne_Nil h_bz]
            simp
            right
            rw [h_0] at h_s
            apply List.In0.of.EqProd_0 h_s.symm
          else
            simp [h_s]
            rw [EqDivMul.of.Ne_0]
            ·
              rw [TailAppend.eq.AppendTail.of.Ne_Nil h_bz]
              simp
            ·
              apply NeProd_0.of.NotIn0
              have := List.NeProd_0.of.NotIn0 h_0
              rw [h_s] at this
              apply List.NotIn0.of.NeProd_0 this
    ·
      aesop

@[path]
private lemma ndarray
  {s s' b : List ℕ}
-- given
  (h : b.length > 0)
  (h_s : s.prod = s'.prod)
  (X : NDArray α s)
  (i : Fin b[0]) :
-- imply
  (X.reshape (b ++ s') (by simp [h_s]))[i]'(by rw [Length.eq.Get_0.of.GtLength_0.ndarray (by grind)]; grind) ≃ X.reshape (b.tail ++ s') (by simp [h_s]) := by
-- proof
  cases b with
  | nil => simp at h
  | cons a b =>
    change Fin a at i
    have hdivt : s.prod ∣ (b ++ s').prod := by
      rw [List.prod_append, h_s]
      exact dvd_mul_left _ _
    apply (SEq.is.Eq _ _).mpr
    apply ndarray_data_injective
    funext j
    if hs0 : s.prod = 0 then
      simp only [NDArray.reshape, hs0, dite_true]
      exact Fin.elim0 (Fin.cast (zero_dvd_iff.mp (hs0 ▸ hdivt)) j)
    else
      simp only [NDArray.reshape, hs0, dite_false]
      suffices hmod : (i.val * (b ++ s').prod + j.val) % s.prod = j.val % s.prod by
        exact congrArg X.data (Fin.ext hmod)
      have hd : s.prod ∣ i.val * (b ++ s').prod := dvd_mul_of_dvd_right hdivt i.val
      have hmod := Nat.ModEq.add_right j.val (Nat.modEq_zero_iff_dvd.mpr hd)
      change (i.val * (b ++ s').prod + j.val) % s.prod = (0 + j.val) % s.prod at hmod
      simpa only [Nat.zero_add] using hmod

#ndarray_fin_providers ndarray


-- created on 2026-07-04
-- updated on 2026-12-27
