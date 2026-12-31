import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Def.Tensor.Tensor.DvdProdS.ListNat
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Nat.Div.eq.One.of.Ne_0
import Lemma.Nat.EqMulDiv
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool Fin Nat Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.SEqReshape.of.Eq)
- [comm 1](?lemma=Tensor.SEq_Reshape.of.Eq)
- [cast](?lemma=Tensor.Reshape.eq.Cast.of.Eq)
-/
@[path, comm 1, cast]
private lemma main
-- given
  (h : s' = s)
  (X : Tensor α s) :
-- imply
  X.reshape s' (by simp_all) ≃ X := by
-- proof
  unfold Tensor.reshape
  apply SEq.of.SEqDataS.Eq h
  simp
  apply SEqCast.of.SEq.Eq
  ·
    simp [h]
    apply EqMulDiv
  ·
    unfold List.Vector.repeat
    rw [h]
    apply SEq.of.All_EqGetS.Eq.fin
    ·
      intro t
      have h_t := t.isLt
      let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
      simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
      simp [h_qr]
      have h_q := q.isLt
      simp [Div.eq.One.of.Ne_0 (show s.prod ≠ 0 by grind)] at h_q
      simp [h_q]
    ·
      apply EqMulDiv

@[path, comm 1, cast]
private lemma ndarray
-- given
  (h : s' = s)
  (X : NDArray α s) :
-- imply
  X.reshape s' (by simp_all) ≃ X := by
-- proof
  apply SEq.of.SEqDataS.Eq.ndarray h
  apply Vector.SEq.of.All_EqGetS.Eq.fun (by simp [h])
  intro t
  simp only [GetElem.fin, NDArray.reshape]
  split
  next h0 =>
    apply Fin.elim0
    apply Fin.cast (n := s'.prod)
    ·
      simp [h, h0]
    ·
      exact t
  next h0 =>
    apply congrArg X.data
    apply Fin.ext
    have h_t := t.isLt
    simp [h] at h_t
    simp [Nat.mod_eq_of_lt h_t]


-- created on 2026-01-12
-- updated on 2026-12-19
