import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Tensor.MulShape.assoc
import Lemma.Vector.GetVal.eq.Get.of.Lt.Lt
import Lemma.Tensor.ValDataMul.eq.Nil.of.EqProdMulShape_0
import Lemma.Tensor.WrapFlatPad1LeftWrapFlat.eq.WrapFlatPad1.of.NeProdMulShape_MulShape_0.NeProdMulShape_0
import Lemma.Tensor.WrapFlatPad1RightWrapFlat.eq.WrapFlatPad1.of.NeProdMulShape_MulShape_0.NeProdMulShape_0
import Lemma.Tensor.WrapFlatPad1Max_LengthMulShape.eq.WrapFlatPad1MaxMax
import Lemma.Tensor.WrapFlatPad1MaxLengthMulShape.eq.WrapFlatPad1MaxMax
open Tensor Vector


/--
Associativity of `Tensor.mul`.

Per-axis `lcm` is associative, and wrapping satisfies
`(i % lcm(a,b)) % a = i % a`, so the data is
`A[i%a] * B[i%b] * C[i%c]` in either association.
-/
@[path]
private lemma main
  [Semigroup α]
-- given
  (A : Tensor α s)
  (B : Tensor α s')
  (C : Tensor α s'') :
-- imply
  (A.mul B).mul C ≃ A.mul (B.mul C) := by
-- proof
  apply SEq.of.SEqDataS.Eq (MulShape.assoc s s' s'')
  refine ⟨?_, ?_⟩
  ·
    exact congrArg List.prod (MulShape.assoc s s' s'')
  ·
    have hn :
      (List.mul_shape (List.mul_shape s s') s'').prod =
          (List.mul_shape s (List.mul_shape s' s'')).prod :=
      congrArg List.prod (MulShape.assoc s s' s'')
    apply HEq.trans (b := cast (congrArg (List.Vector α) hn.symm) (A.mul (B.mul C)).data)
    ·
      apply heq_of_eq
      apply Subtype.ext
      rw [ValCast.eq.Val.of.Eq hn.symm]
      if hz : (List.mul_shape (List.mul_shape s s') s'').prod = 0 then
        rw [ValDataMul.eq.Nil.of.EqProdMulShape_0 (A.mul B) C hz,
          ValDataMul.eq.Nil.of.EqProdMulShape_0 A (B.mul C)
            (by rwa [← MulShape.assoc])]
      else
        have hz' : (List.mul_shape s (List.mul_shape s' s'')).prod ≠ 0 := by
          rwa [← MulShape.assoc]
        have hAB : (List.mul_shape s s').prod ≠ 0 := by
          intro h
          exact hz ((mul_shape_prod_eq_zero_iff _ _).mpr (Or.inl h))
        have hBC : (List.mul_shape s' s'').prod ≠ 0 := by
          intro h
          exact hz' ((mul_shape_prod_eq_zero_iff s (List.mul_shape s' s'')).mpr (Or.inr h))
        apply List.ext_getElem
        ·
          rw [show ((A.mul B).mul C).data.val.length =
                (List.mul_shape (List.mul_shape s s') s'').prod
              from ((A.mul B).mul C).data.property,
            show (A.mul (B.mul C)).data.val.length =
                (List.mul_shape s (List.mul_shape s' s'')).prod
              from (A.mul (B.mul C)).data.property,
            hn]
        ·
          intro i hi₁ hi₂
          have hi : i < (List.mul_shape (List.mul_shape s s') s'').prod := by
            rwa [← ((A.mul B).mul C).data.property]
          have hi' : i < (List.mul_shape s (List.mul_shape s' s'')).prod := by
            rwa [← (A.mul (B.mul C)).data.property]
          rw [GetVal.eq.Get.of.Lt.Lt ((A.mul B).mul C).data hi hi₁,
            GetVal.eq.Get.of.Lt.Lt (A.mul (B.mul C)).data hi' hi₂,
            get_mul (A.mul B) C hz ⟨i, hi⟩,
            get_mul A (B.mul C) hz' ⟨i, hi'⟩]
          have jL :
            List.wrapFlat
              (pad1 (List.mul_shape s s')
                ((List.mul_shape s s').length ⊔ s''.length))
                (List.mul_shape (List.mul_shape s s') s'') i <
                (List.mul_shape s s').prod := by
            have := wrapFlat_lt
              (pad1 (List.mul_shape s s')
                ((List.mul_shape s s').length ⊔ s''.length))
              (List.mul_shape (List.mul_shape s s') s'')
              (by rw [pad1_length _ _ le_sup_left, mul_shape_length (List.mul_shape s s') s''])
              (by rwa [pad1_prod]) i
            rwa [pad1_prod] at this
          have jR :
            List.wrapFlat
              (pad1 (List.mul_shape s' s'')
                (s.length ⊔ (List.mul_shape s' s'').length))
                (List.mul_shape s (List.mul_shape s' s'')) i <
                (List.mul_shape s' s'').prod := by
            have := wrapFlat_lt
              (pad1 (List.mul_shape s' s'')
                (s.length ⊔ (List.mul_shape s' s'').length))
              (List.mul_shape s (List.mul_shape s' s''))
              (by rw [pad1_length _ _ le_sup_right, mul_shape_length s (List.mul_shape s' s'')])
              (by rwa [pad1_prod]) i
            rwa [pad1_prod] at this
          rw [get_mul A B hAB ⟨_, jL⟩, get_mul B C hBC ⟨_, jR⟩]
          rw [_root_.mul_assoc]
          have hA :
            List.wrapFlat (pad1 s (s.length ⊔ s'.length)) (List.mul_shape s s')
              (List.wrapFlat
                (pad1 (List.mul_shape s s')
                  ((List.mul_shape s s').length ⊔ s''.length))
                  (List.mul_shape (List.mul_shape s s') s'') i) =
                List.wrapFlat (pad1 s (s.length ⊔ (List.mul_shape s' s'').length))
                (List.mul_shape s (List.mul_shape s' s'')) i := by
            rw [WrapFlatPad1LeftWrapFlat.eq.WrapFlatPad1.of.NeProdMulShapeMulShape_0.NeProdMulShape_0 (s := s) (s' := s') (s'' := s'') i hAB hz,
              WrapFlatPad1Max_LengthMulShape.eq.WrapFlatPad1MaxMax, MulShape.assoc]
          have hB :
            List.wrapFlat (pad1 s' (s.length ⊔ s'.length)) (List.mul_shape s s')
              (List.wrapFlat
                (pad1 (List.mul_shape s s')
                  ((List.mul_shape s s').length ⊔ s''.length))
                  (List.mul_shape (List.mul_shape s s') s'') i) =
                List.wrapFlat (pad1 s' (s'.length ⊔ s''.length)) (List.mul_shape s' s'')
                (List.wrapFlat
                  (pad1 (List.mul_shape s' s'')
                    (s.length ⊔ (List.mul_shape s' s'').length))
                  (List.mul_shape s (List.mul_shape s' s'')) i) := by
            rw [WrapFlatPad1RightWrapFlat.eq.WrapFlatPad1.of.NeProdMulShapeMulShape_0.NeProdMulShape_0 (s := s) (s' := s') (s'' := s'') i hAB hz,
              WrapFlatPad1LeftWrapFlat.eq.WrapFlatPad1.of.NeProdMulShape_MulShape_0.NeProdMulShape_0 (s := s) (s' := s') (s'' := s'') i hBC hz',
              MulShape.assoc]
          have hC :
            List.wrapFlat (pad1 s'' ((List.mul_shape s s').length ⊔ s''.length))
              (List.mul_shape (List.mul_shape s s') s'') i =
                List.wrapFlat (pad1 s'' (s'.length ⊔ s''.length)) (List.mul_shape s' s'')
                (List.wrapFlat
                  (pad1 (List.mul_shape s' s'')
                    (s.length ⊔ (List.mul_shape s' s'').length))
                  (List.mul_shape s (List.mul_shape s' s'')) i) := by
            rw [WrapFlatPad1MaxLengthMulShape.eq.WrapFlatPad1MaxMax,
              WrapFlatPad1RightWrapFlat.eq.WrapFlatPad1.of.NeProdMulShape_MulShape_0.NeProdMulShape_0 (s := s) (s' := s') (s'' := s'') i hBC hz',
              MulShape.assoc]
          refine congrArg₂ HMul.hMul ?_ (congrArg₂ HMul.hMul ?_ ?_)
          ·
            apply congrArg
            exact Fin.eq_of_val_eq hA
          ·
            apply congrArg
            exact Fin.eq_of_val_eq hB
          ·
            apply congrArg
            exact Fin.eq_of_val_eq hC
    ·
      apply cast_heq

@[path]
private lemma ndarray
  [Semigroup α]
-- given
  (A : NDArray α s)
  (B : NDArray α s')
  (C : NDArray α s'') :
-- imply
  (A.mul B).mul C ≃ A.mul (B.mul C) := by
-- proof
  have hshape := MulShape.assoc s s' s''
  apply SEq.of.SEqDataS.Eq.ndarray hshape
  have hprod : (List.mul_shape (List.mul_shape s s') s'').prod =
      (List.mul_shape s (List.mul_shape s' s'')).prod :=
    congrArg List.prod hshape
  refine ⟨hprod, ?_⟩
  apply HEq.trans (b := cast (congrArg (fun k => Fin k → α) hprod.symm)
    (A.mul (B.mul C)).data)
  ·
    apply heq_of_eq
    funext i
    have hcastEval {m p : ℕ} (h : m = p) (v : Fin p → α) (j : Fin m) :
      cast (congrArg (fun k => Fin k → α) h.symm) v j = v (j.cast h) := by
      subst h
      rfl
    rw [hcastEval hprod]
    if hz : (List.mul_shape (List.mul_shape s s') s'').prod = 0 then
      exact Fin.elim0 (Fin.cast hz i)
    else
      have hz' : (List.mul_shape s (List.mul_shape s' s'')).prod ≠ 0 := by
        intro h
        exact hz (by rwa [hprod])
      have hAB : (List.mul_shape s s').prod ≠ 0 := by
        intro h
        exact hz ((mul_shape_prod_eq_zero_iff _ _).mpr (Or.inl h))
      have hBC : (List.mul_shape s' s'').prod ≠ 0 := by
        intro h
        exact hz' ((mul_shape_prod_eq_zero_iff s (List.mul_shape s' s'')).mpr (Or.inr h))
      have hval : (i.cast hprod).val = i.val := rfl
      simp only [NDArray.mul, hz, hz', hAB, hBC, dite_false, hval]
      set n : ℕ := i.val
      rw [_root_.mul_assoc]
      have hA :
        List.wrapFlat (pad1 s (s.length ⊔ s'.length)) (List.mul_shape s s')
          (List.wrapFlat
            (pad1 (List.mul_shape s s')
              ((List.mul_shape s s').length ⊔ s''.length))
            (List.mul_shape (List.mul_shape s s') s'') n) =
        List.wrapFlat (pad1 s (s.length ⊔ (List.mul_shape s' s'').length))
          (List.mul_shape s (List.mul_shape s' s'')) n := by
        rw [WrapFlatPad1LeftWrapFlat.eq.WrapFlatPad1.of.NeProdMulShapeMulShape_0.NeProdMulShape_0 (s := s) (s' := s') (s'' := s'') n hAB hz,
          WrapFlatPad1Max_LengthMulShape.eq.WrapFlatPad1MaxMax, MulShape.assoc]
      have hB :
        List.wrapFlat (pad1 s' (s.length ⊔ s'.length)) (List.mul_shape s s')
          (List.wrapFlat
            (pad1 (List.mul_shape s s')
              ((List.mul_shape s s').length ⊔ s''.length))
            (List.mul_shape (List.mul_shape s s') s'') n) =
        List.wrapFlat (pad1 s' (s'.length ⊔ s''.length)) (List.mul_shape s' s'')
          (List.wrapFlat
            (pad1 (List.mul_shape s' s'')
              (s.length ⊔ (List.mul_shape s' s'').length))
            (List.mul_shape s (List.mul_shape s' s'')) n) := by
        rw [WrapFlatPad1RightWrapFlat.eq.WrapFlatPad1.of.NeProdMulShapeMulShape_0.NeProdMulShape_0 (s := s) (s' := s') (s'' := s'') n hAB hz,
          WrapFlatPad1LeftWrapFlat.eq.WrapFlatPad1.of.NeProdMulShape_MulShape_0.NeProdMulShape_0 (s := s) (s' := s') (s'' := s'') n hBC hz',
          MulShape.assoc]
      have hC :
        List.wrapFlat (pad1 s'' ((List.mul_shape s s').length ⊔ s''.length))
          (List.mul_shape (List.mul_shape s s') s'') n =
        List.wrapFlat (pad1 s'' (s'.length ⊔ s''.length)) (List.mul_shape s' s'')
          (List.wrapFlat
            (pad1 (List.mul_shape s' s'')
              (s.length ⊔ (List.mul_shape s' s'').length))
            (List.mul_shape s (List.mul_shape s' s'')) n) := by
        rw [WrapFlatPad1MaxLengthMulShape.eq.WrapFlatPad1MaxMax,
          WrapFlatPad1RightWrapFlat.eq.WrapFlatPad1.of.NeProdMulShape_MulShape_0.NeProdMulShape_0 (s := s) (s' := s') (s'' := s'') n hBC hz',
          MulShape.assoc]
      refine congrArg₂ HMul.hMul ?_ (congrArg₂ HMul.hMul ?_ ?_)
      ·
        apply congrArg
        exact Fin.eq_of_val_eq hA
      ·
        apply congrArg
        exact Fin.eq_of_val_eq hB
      ·
        apply congrArg
        exact Fin.eq_of_val_eq hC
  ·
    apply cast_heq


-- created on 2026-09-06
-- updated on 2026-12-29
