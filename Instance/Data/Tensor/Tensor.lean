module
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Tensor.Tensor_EraseIdx.FinGet.FinLength
public import Lemma.List.ProdSet.eq.MulProd_Mul_Prod.of.GtLength
public import Def.Tensor.ListNat
public import Def.Data.Vector.Basic.Part2
public import Init.Data.List.Nat.Prod
public import Def.Tensor.Tensor_EraseIdx.Nat
public import Instance.Zero.Tensor
public import Instance.One.Tensor
public import Instance.NatCast.Tensor
public import Instance.NNRatCast.Tensor
public import Instance.Add.Tensor
public import Instance.HAdd.Tensor.Type.Tensor
public import Instance.HAdd.Tensor.Tensor.Tensor
public import Instance.HSub.Tensor.Type.Tensor
public import Instance.HSub.Tensor.Tensor.Tensor
public import Instance.Mul.Tensor
public import Instance.HMul.Tensor.Tensor.Tensor
public import Instance.HMul.Type.Tensor.Tensor
public import Instance.HMul.Tensor.Type.Tensor
public import Instance.Div.Tensor
public import Instance.HDiv.Tensor.Type.Tensor
public import Instance.HDiv.Tensor.Tensor.Tensor
public import Instance.Neg.Tensor
public import Instance.Inv.Tensor
public import Instance.Sub.Tensor
public import Instance.SMul.Nat.Tensor
public import Instance.SMul.Int.Tensor
public import Instance.Pow.Tensor.Nat
public import Instance.Pow.Tensor.Int
public import Instance.LE.Tensor
public import Instance.LT.Tensor
public import Def.Tensor_Append.Tensor_Append.Tensor_Append
public import Def.ListNat.SimeqSize_FinProd
public import Def.Tensor.Tensor.DvdProdS.ListNat
public import Def.Data.Tensor.Unsqueeze
public import Def.Tensor.Tensor_Set.Nat.FinLength
public import Notation.Data.Tensor.Permute
public import Def.Tensor.Type
public import Def.Tensor_Cons_Cons.Tensor_Cons_ConsAdd.Tensor_Cons_Cons
public import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
public import Def.Tensor_Cons.Tensor_ConsAdd.Tensor_Cons
public import Lemma.Bool.HEq.All_HEq
public import Lemma.Nat.Le_Sub_1.of.Lt
public import Lemma.Nat.LtAddS.is.Lt
public import Lemma.Fin.GtVal_0.Ne
public import Lemma.Nat.LtSub_1S.Lt.Ne_0
public import Lemma.Nat.Ge_1.of.Gt_0
public import Lemma.Nat.EqAddSub.of.Ge
public import Lemma.Nat.EqAddMulDiv
public import Lemma.Int.LtToNatAddMulDivSub1Sign2.In_IcoNeg
public import Lemma.List.MapEnumerateCons.eq.Cons_MapEnumerate.All_Eq
public import Lemma.List.HeadD.eq.Get_0.GtLength_0
public import Lemma.List.LengthDrop_1.ge.Sub_1.GeLength.Gt_1
public import Lemma.List.GtLength_0.In_CartesianProduct
public import Lemma.List.EqConsGet_0Tail.GtLength_0
public import Lemma.List.GtLength_0.GtLengthTake
public import Lemma.List.EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1
public import Lemma.List.Sub_1.lt.LengthTail.In_Ioo0Length
public import Lemma.List.GetTail.eq.Get_Add_1.Lt_SubLength_1
public import Lemma.List.LengthEraseIdx.eq.SubLength_1.of.GtLength
public import Lemma.List.GetEraseIdx.eq.Get.of.Gt.GtLength
public import Lemma.List.In_CartesianProduct.In_CartesianProductCons
public import Lemma.List.Lt.In_CartesianProductCons
public import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
public import Lemma.Tensor.GtLength_0.of.GtLength_0
public import Lemma.Tensor.Eq.is.EqDataS
public import Lemma.Tensor.DataAdd.eq.AddDataS
public import Lemma.Tensor.DataMul.eq.MulDataS
public import Lemma.Tensor.DataDiv.eq.DivDataS
public import Lemma.Tensor.DataNeg.eq.NegData
public import Lemma.Tensor.DataInv.eq.InvData
public import Lemma.Tensor.EqData0'0
public import Lemma.Tensor.Length.eq.Get_0.of.GtLength
public import Lemma.Tensor.EqLength
public import Lemma.Tensor.LengthMap.eq.Length
public import Lemma.Tensor.Eq.is.Item
public import Def.Tensor.Nat
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
public import Def.Data.List.List.Basic
public import Def.Slice.FunFinS.Nat
public import Lemma.Nat.MulMul.eq.Mul_Mul
public import Def.Tensor.Tensor_Drop_Length.In_CartesianProductTake_Length.ListNat
public import Def.Tensor.Tensor_AppendMapEnumerate_Fun_LengthIndex_Drop_Length.ListSlice
@[expose] public section
open Bool Nat Int List Tensor


theorem ndarray_data_injective : Function.Injective (NDArray.data : NDArray α s → Fin s.prod → α) := by
  intro A B h
  cases A
  cases B
  cases h
  rfl

instance : GetElem (Tensor α s) ℕ (Tensor α s.tail) fun X i => i < X.length where
  getElem := fun X i h => X.get ⟨i, h⟩

instance : GetElem (NDArray α s) ℕ (NDArray α s.tail) fun X i => i < X.length where
  getElem := fun X i h => X.get ⟨i, h⟩

instance : GetElem (Tensor α s) ℤ (Tensor α s.tail) fun X i => i ∈ Ico (-X.length : ℤ) X.length where
  getElem := fun X i h => by
    have := LtToNatAddMulDivSub1Sign2.In_IcoNeg h
    let i := Slice.Add_Mul_DivSub1Sign_2 X.length i
    exact X[i.toNat]

instance : GetElem (Tensor α s) (Tensor ℕ []) (Tensor α s.tail) fun X i => i.data[0] < X.length where
  getElem := fun X i _ => X[i.data[0]]

instance : GetElem (Tensor α s) (Tensor ℤ []) (Tensor α s.tail) fun X i => i.data[0] ∈ Ico (-X.length : ℤ) X.length where
  getElem := fun X i _ => X[i.data[0]]

instance : GetElem (Tensor α s) (Tensor ℕ [n].tail) (Tensor α s.tail) fun X i => i.data[0] < X.length where
  getElem := fun X i _ => X[i.data[0]]

instance : GetElem (Tensor α s) (Tensor ℤ [n].tail) (Tensor α s.tail) fun X i => i.data[0] ∈ Ico (-X.length : ℤ) X.length where
  getElem := fun X i _ => X[i.data[0]]

instance : GetElem (Tensor α (m :: s)) (Tensor (Fin k) [n].tail) (Tensor α s) fun _ _ => k ≤ m where
  getElem := fun X i _ => X[i.data[0]]

instance [AddSemigroup α] : AddSemigroup (Tensor α s) where
  add_assoc a b c := by
    apply Eq.of.EqDataS
    simp [DataAdd.eq.AddDataS]
    apply add_assoc

instance [AddZeroClass α] : AddZeroClass (Tensor α s) where
  zero_add X := by
    apply Eq.of.EqDataS
    rw [DataAdd.eq.AddDataS]
    simp [EqData0'0]
  add_zero X := by
    apply Eq.of.EqDataS
    rw [DataAdd.eq.AddDataS]
    simp [EqData0'0]

instance [MulZeroClass α] : MulZeroClass (Tensor α s) where
  zero_mul X := by
    apply Eq.of.EqDataS
    rw [DataMul.eq.MulDataS]
    simp [EqData0'0]
  mul_zero X := by
    apply Eq.of.EqDataS
    rw [DataMul.eq.MulDataS]
    simp [EqData0'0]

instance [NegZeroClass α] : NegZeroClass (Tensor α s) where
  neg_zero := by
    apply Eq.of.EqDataS
    rw [DataNeg.eq.NegData]
    simp [EqData0'0]

instance [AddCommMagma α] : AddCommMagma (Tensor α s) where
  add_comm X Y := by
    apply Eq.of.EqDataS
    simp [DataAdd.eq.AddDataS]
    apply add_comm

instance [AddMonoid α] : AddMonoid (Tensor α s) where
  zero_add
  add_zero
  nsmul n X := ⟨n • X.data⟩
  nsmul_zero X := by
    apply Eq.of.EqDataS
    apply AddMonoid.nsmul_zero
  nsmul_succ n X := by
    apply Eq.of.EqDataS
    apply AddMonoid.nsmul_succ

instance [AddCommSemigroup α] : AddCommSemigroup (Tensor α n) where
  add_comm

instance [AddCommMonoid α] : AddCommMonoid (Tensor α s) where
  zero_add
  add_zero
  add_comm
  nsmul := NSMul.nsmul
  nsmul_zero := AddMonoid.nsmul_zero
  nsmul_succ := AddMonoid.nsmul_succ

instance [AddCommMonoid α] : AddCommMonoid (NDArray α s) :=
  Function.Injective.addCommMonoid NDArray.data ndarray_data_injective
    rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance [Mul α] [Add α] [LeftDistribClass α]: LeftDistribClass (Tensor α n) where
  left_distrib A B C := by
    apply Eq.of.EqDataS
    simp [DataAdd.eq.AddDataS]
    simp [DataMul.eq.MulDataS]
    rw [DataAdd.eq.AddDataS]
    apply left_distrib

instance [Mul α] [Add α] [RightDistribClass α]: RightDistribClass (Tensor α n) where
  right_distrib A B C := by
    apply Eq.of.EqDataS
    simp [DataAdd.eq.AddDataS]
    simp [DataMul.eq.MulDataS]
    rw [DataAdd.eq.AddDataS]
    apply right_distrib

instance [Distrib α] : Distrib (Tensor α s) where
  left_distrib
  right_distrib

instance [NonUnitalNonAssocSemiring α] : NonUnitalNonAssocSemiring (Tensor α s) where
  zero_mul
  mul_zero
  left_distrib
  right_distrib

instance [NonUnitalNonAssocSemiring α] : NonUnitalNonAssocSemiring (NDArray α s) :=
  Function.Injective.nonUnitalNonAssocSemiring NDArray.data ndarray_data_injective
    rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [Semigroup α] : Semigroup (Tensor α s) where
  mul_assoc A B C := by
    apply Eq.of.EqDataS
    simp [DataMul.eq.MulDataS]
    apply mul_assoc

instance [Semigroup α] : Semigroup (NDArray α s) :=
  Function.Injective.semigroup NDArray.data ndarray_data_injective
    (fun _ _ => rfl)

instance [SemigroupWithZero α] : SemigroupWithZero (Tensor α s) where
  mul_assoc
  zero_mul
  mul_zero

instance [SemigroupWithZero α] : SemigroupWithZero (NDArray α s) :=
  Function.Injective.semigroupWithZero NDArray.data ndarray_data_injective
    rfl (fun _ _ => rfl)

instance [NonUnitalSemiring α] : NonUnitalSemiring (Tensor α s) where
  mul_assoc

instance [NonUnitalSemiring α] : NonUnitalSemiring (NDArray α s) :=
  Function.Injective.nonUnitalSemiring NDArray.data ndarray_data_injective
    rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [MulOneClass α] : MulOneClass (Tensor α s) where
  one_mul a := by
    apply Eq.of.EqDataS
    rw [DataMul.eq.MulDataS]
    apply one_mul
  mul_one a := by
    apply Eq.of.EqDataS
    rw [DataMul.eq.MulDataS]
    apply mul_one

instance [MulOneClass α] : MulOneClass (NDArray α s) :=
  Function.Injective.mulOneClass NDArray.data ndarray_data_injective
    rfl (fun _ _ => rfl)

instance [MulZeroOneClass α] : MulZeroOneClass (Tensor α s) where
  one_mul
  mul_one
  zero_mul
  mul_zero

instance [MulZeroOneClass α] : MulZeroOneClass (NDArray α s) :=
  Function.Injective.mulZeroOneClass NDArray.data ndarray_data_injective
    rfl rfl (fun _ _ => rfl)

instance [NatCast α] : NatCast (Tensor α n) where
  natCast a := ⟨NatCast.natCast a⟩

instance [NatCast α] : NatCast (NDArray α s) where
  natCast a := ⟨fun _ => NatCast.natCast a⟩

instance [IntCast α] : IntCast (NDArray α s) where
  intCast a := ⟨fun _ => IntCast.intCast a⟩

instance [AddMonoidWithOne α] : AddMonoidWithOne (Tensor α s) where
  natCast_zero := by
    simp [NatCast.natCast]
    rfl
  natCast_succ a := by
    apply Eq.of.EqDataS
    rw [DataAdd.eq.AddDataS]
    apply AddMonoidWithOne.natCast_succ

instance [AddMonoidWithOne α] : AddMonoidWithOne (NDArray α s) :=
  Function.Injective.addMonoidWithOne NDArray.data ndarray_data_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

instance [AddCommMonoidWithOne α] : AddCommMonoidWithOne (Tensor α s) where
  add_comm

instance [AddCommMonoidWithOne α] : AddCommMonoidWithOne (NDArray α s) where
  add_comm

instance [NonAssocSemiring α] : NonAssocSemiring (Tensor α s) where
  one_mul
  mul_one
  zero_mul
  mul_zero
  left_distrib
  right_distrib
  natCast_zero := AddMonoidWithOne.natCast_zero
  natCast_succ := AddMonoidWithOne.natCast_succ

instance [NonAssocSemiring α] : NonAssocSemiring (NDArray α s) :=
  Function.Injective.nonAssocSemiring NDArray.data ndarray_data_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

instance [MonoidWithZero α] : MonoidWithZero (Tensor α s) where
  one_mul
  mul_one
  zero_mul
  mul_zero

instance [MonoidWithZero α] : MonoidWithZero (NDArray α s) :=
  Function.Injective.monoidWithZero NDArray.data ndarray_data_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance [Semiring α] : Semiring (Tensor α s) where
  one_mul
  mul_one
  natCast_zero := AddMonoidWithOne.natCast_zero
  natCast_succ := AddMonoidWithOne.natCast_succ

instance [Semiring α] : Semiring (NDArray α s) :=
  Function.Injective.semiring NDArray.data ndarray_data_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

instance [Monoid α] : Monoid (Tensor α s) where
  one_mul
  mul_one

instance [Monoid α] : Monoid (NDArray α s) :=
  Function.Injective.monoid NDArray.data ndarray_data_injective
    rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance [SubNegMonoid α] : SubNegMonoid (Tensor α s) where
  zsmul n v := ⟨n • v.data⟩
  zsmul_zero' x := by
    apply Eq.of.EqDataS
    simp only [HSMul.hSMul, SMul.smul]
    exact SubNegMonoid.zsmul_zero' x.data
  zsmul_succ' n x := by
    apply Eq.of.EqDataS
    rw [DataAdd.eq.AddDataS]
    simp only [HSMul.hSMul, SMul.smul]
    convert SubNegMonoid.zsmul_succ' n x.data using 1
  zsmul_neg' n x := by
    apply Eq.of.EqDataS
    rw [DataNeg.eq.NegData]
    simp only [HSMul.hSMul, SMul.smul]
    convert SubNegMonoid.zsmul_neg' n x.data using 1

instance [AddGroup α] : AddGroup (Tensor α s) where
  neg_add_cancel x := by
    apply Eq.of.EqDataS
    rw [DataAdd.eq.AddDataS]
    rw [DataNeg.eq.NegData]
    simp [EqData0'0]

instance [DivInvMonoid α] : DivInvMonoid (Tensor α s) where
  div_eq_mul_inv a b := by
    apply Eq.of.EqDataS
    rw [DataDiv.eq.DivDataS]
    rw [DataMul.eq.MulDataS]
    rw [DataInv.eq.InvData]
    rw [DivInvMonoid.div_eq_mul_inv]

instance [DivInvMonoid α] : DivInvMonoid (NDArray α s) :=
  Function.Injective.divInvMonoid NDArray.data ndarray_data_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [NeZero s.prod] [Nontrivial α] : Nontrivial (Tensor α s) where
  exists_pair_ne := by
    let ⟨a, b, h_eq⟩ := Nontrivial.exists_pair_ne (α := List.Vector α s.prod)
    use ⟨a⟩, ⟨b⟩
    simp_all

instance [CommMagma α] : CommMagma (Tensor α s) where
  mul_comm X Y := by
    apply Eq.of.EqDataS
    simp [DataMul.eq.MulDataS]
    apply mul_comm

instance [CommSemigroup α] : CommSemigroup (Tensor α s) where
  mul_assoc := mul_assoc
  mul_comm := mul_comm

instance [CommMonoid α] : CommMonoid (Tensor α s) where
  mul_comm := mul_comm

instance [CommMonoid α] : CommMonoid (NDArray α s) :=
  Function.Injective.commMonoid NDArray.data ndarray_data_injective
    rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance [CommSemiring α] : CommSemiring (Tensor α s) where
  mul_comm := mul_comm

instance [CommSemiring α] : CommSemiring (NDArray α s) :=
  Function.Injective.commSemiring NDArray.data ndarray_data_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

instance [AddCommGroup α] : AddCommGroup (Tensor α s) where
  add_comm := add_comm

instance [AddCommGroup α] : AddCommGroup (NDArray α s) :=
  Function.Injective.addCommGroup NDArray.data ndarray_data_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddGroup α] : AddGroup (NDArray α s) :=
  Function.Injective.addGroup NDArray.data ndarray_data_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddGroupWithOne α] : AddGroupWithOne (Tensor α s) where

instance [AddGroupWithOne α] : AddGroupWithOne (NDArray α s) :=
  Function.Injective.addGroupWithOne NDArray.data ndarray_data_injective
    rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

instance [Ring α] : Ring (Tensor α s) where

instance [Ring α] : Ring (NDArray α s) :=
  Function.Injective.ring NDArray.data ndarray_data_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

instance [CommRing α] : CommRing (Tensor α s) where

instance [CommRing α] : CommRing (NDArray α s) :=
  Function.Injective.commRing NDArray.data ndarray_data_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

instance [Add α] [IsLeftCancelAdd α] : IsLeftCancelAdd (Tensor α s) where
  add_left_cancel a := by
    unfold IsAddLeftRegular Function.Injective
    intro a₁ a₂ h
    simp at h
    apply Eq.of.EqDataS
    have h := congrArg Tensor.data h
    simp [DataAdd.eq.AddDataS] at h
    assumption

instance [AddLeftCancelSemigroup α] : AddLeftCancelSemigroup (Tensor α s) where

instance [AddLeftCancelMonoid α] : AddLeftCancelMonoid (Tensor α s) where

instance [AddCancelCommMonoid α] : AddCancelCommMonoid (Tensor α s) where

/--
0-d tensors inherit a linear order from the underlying scalar type.
Note: this coexists with the pointwise `LE` instance on `Tensor`; absolute value
uses the `Max` from this `LinearOrder`.
-/
noncomputable instance [LinearOrder α] : LinearOrder (Tensor α []) :=
  LinearOrder.lift' Tensor.item (by apply Eq.of.Item)

/-- Transport `LinearOrder` along any shape with length 0 (i.e. `s = []`). -/
noncomputable instance (priority := low) [LinearOrder α] {s : List ℕ}
  [Fact (s.length = 0)] : LinearOrder (Tensor α s) :=
  List.eq_nil_of_length_eq_zero (Fact.out (p := s.length = 0)) ▸
    inferInstanceAs (LinearOrder (Tensor α []))

/--
0-d NDArrays inherit a linear order from the underlying scalar type.
Note: this coexists with the pointwise `LE` instance on `NDArray`; absolute value
uses the `Max` from this `LinearOrder`.
-/
noncomputable instance [LinearOrder α] : LinearOrder (NDArray α []) :=
  LinearOrder.lift' NDArray.item <| by
    intro A B h
    apply ndarray_data_injective
    funext i
    fin_cases i
    exact h

/-- Transport `LinearOrder` along any shape with length 0 (i.e. `s = []`). -/
noncomputable instance (priority := low) [LinearOrder α] {s : List ℕ}
  [Fact (s.length = 0)] : LinearOrder (NDArray α s) :=
  List.eq_nil_of_length_eq_zero (Fact.out (p := s.length = 0)) ▸
    inferInstanceAs (LinearOrder (NDArray α []))

/-- Two-element lists have length 2. -/
instance {a b : ℕ} : Fact ([a, b].length = 2) := ⟨rfl⟩

/-- Batch shape of a square matrix determinant is empty. -/
instance {s : List ℕ} [Fact (s.length = 2)] :
  Fact ((s.take (s.length - 2)).length = 0) :=
  ⟨by simp [Fact.out (p := s.length = 2)]⟩

