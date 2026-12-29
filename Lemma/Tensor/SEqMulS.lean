import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Tensor.MulShape.comm
import Lemma.Vector.GetVal.eq.Get.of.Lt.Lt
import Lemma.Tensor.ValDataMul.eq.Nil.of.EqProdMulShape_0
open Tensor Vector


@[path]
private lemma main
  [CommMagma α]
-- given
  (A : Tensor α s)
  (B : Tensor α s') :
-- imply
  A.mul B ≃ B.mul A := by
-- proof
  apply SEq.of.SEqDataS.Eq (MulShape.comm s s')
  refine ⟨?_, ?_⟩
  ·
    exact congrArg List.prod (MulShape.comm s s')
  ·
    have hn :
      (List.mul_shape s s').prod = (List.mul_shape s' s).prod :=
      congrArg List.prod (MulShape.comm s s')
    apply HEq.trans (b := cast (congrArg (List.Vector α) hn.symm) (B.mul A).data)
    ·
      apply heq_of_eq
      apply Subtype.ext
      rw [ValCast.eq.Val.of.Eq hn.symm]
      if hz : (List.mul_shape s s').prod = 0 then
        rw [ValDataMul.eq.Nil.of.EqProdMulShape_0 A B hz,
          ValDataMul.eq.Nil.of.EqProdMulShape_0 B A (by rwa [← MulShape.comm])]
      else
        have hz' : (List.mul_shape s' s).prod ≠ 0 := by
          rwa [← MulShape.comm]
        apply List.ext_getElem
        ·
          rw [show (A.mul B).data.val.length = (List.mul_shape s s').prod
              from (A.mul B).data.property,
            show (B.mul A).data.val.length = (List.mul_shape s' s).prod
              from (B.mul A).data.property,
            hn]
        ·
          intro i hi₁ hi₂
          have hi : i < (List.mul_shape s s').prod := by
            rwa [← (A.mul B).data.property]
          have hi' : i < (List.mul_shape s' s).prod := by
            rwa [← (B.mul A).data.property]
          rw [GetVal.eq.Get.of.Lt.Lt (A.mul B).data hi hi₁,
            GetVal.eq.Get.of.Lt.Lt (B.mul A).data hi' hi₂,
            get_mul A B hz ⟨i, hi⟩,
            get_mul B A hz' ⟨i, hi'⟩]
          have hmax : s.length ⊔ s'.length = s'.length ⊔ s.length := max_comm _ _
          have hout : List.mul_shape s s' = List.mul_shape s' s :=
            MulShape.comm s s'
          simp [hmax, hout]
          exact _root_.mul_comm _ _
    ·
      apply cast_heq

@[path]
private lemma ndarray
  [CommMagma α]
-- given
  (A : NDArray α s)
  (B : NDArray α s') :
-- imply
  A.mul B ≃ B.mul A := by
-- proof
  let hshape := MulShape.comm s s'
  apply SEq.of.SEqDataS.Eq.ndarray hshape
  refine SEq.of.All_EqGetS.Eq.fun (congrArg List.prod hshape) ?_
  intro i
  if hz : (List.mul_shape s s').prod = 0 then
    exact Fin.elim0 (Fin.cast hz i)
  else
    simp only [NDArray.mul, hz, dite_false]
    have hz' : (List.mul_shape s' s).prod ≠ 0 := by
      rwa [← hshape]
    simp only [hz', dite_false]
    have hmax : s.length ⊔ s'.length = s'.length ⊔ s.length := max_comm _ _
    have hout : List.mul_shape s s' = List.mul_shape s' s := hshape
    simp only [hmax, hout]
    exact _root_.mul_comm _ _


-- created on 2026-09-06
-- updated on 2026-12-17
