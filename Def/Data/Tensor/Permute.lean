module

public import Def.Data.Tensor.Defs.Part4
public import Def.Data.Vector.Basic.Part2

@[expose] public section
open Bool Nat Int List Lean Tensor


def Tensor.rotate (X : Tensor α s) (i : ℕ): Tensor α (s.rotate i) :=
  let k := i % s.length
  let data : List.Vector α (List.drop k s ++ List.take k s).prod := cast (by simp) (X.data.splitAt k).transpose.flatten
  ⟨cast (by rw [Eq.symm (Rotate.eq.AppendDrop__Take s i)]) data⟩

/-- The `NDArray` counterpart of `Tensor.rotate`, acting directly on flat function data. -/
def NDArray.rotate (X : NDArray α s) (i : ℕ) : NDArray α (s.rotate i) :=
  let k := i % s.length
  have hprod : (s.rotate i).prod = (s.drop k).prod * (s.take k).prod := by
    rw [Rotate.eq.AppendDrop__Take s i]
    simp [List.prod_append, k]
  ⟨cast (congrArg (fun n => Fin n → α) hprod.symm)
    (Function.flatten (fun j i => Function.splitAt X.data k i j))⟩

def Tensor.permuteHead (X : Tensor α s) (size : ℕ) : Tensor α ((s.take size).rotate 1 ++ s.drop size) :=
  let X : Tensor _ (s.take size) := ⟨X.data.splitAt size⟩
  let X := X.rotate 1
  ⟨cast (by simp_all) X.data.flatten⟩

/-- The `NDArray` counterpart of `Tensor.permuteHead`, acting directly on flat function data. -/
def NDArray.permuteHead (X : NDArray α s) (size : ℕ) :
    NDArray α ((s.take size).rotate 1 ++ s.drop size) :=
  let rows : NDArray (Fin (s.drop size).prod → α) (s.take size) :=
    ⟨Function.splitAt X.data size⟩
  have hprod : ((s.take size).rotate 1 ++ s.drop size).prod =
      ((s.take size).rotate 1).prod * (s.drop size).prod := by
    simp [List.prod_append]
  ⟨cast (congrArg (fun n => Fin n → α) hprod.symm)
    (Function.flatten (NDArray.rotate rows 1).data)⟩

def Tensor.permuteTail (X : Tensor α s) (size : ℕ) : Tensor α (s.take (s.length - size) ++ (s.drop (s.length - size)).rotate (size ⊓ s.length - 1)) :=
  let data : List.Vector (List.Vector α ((s.drop (s.length - size)).rotate (size ⊓ s.length - 1)).prod) (s.take (s.length - size)).prod := (X.data.splitAt (s.length - size)).map fun data =>
    let X : Tensor _ (s.drop (s.length - size)) := ⟨data⟩
    (X.rotate (size ⊓ s.length - 1)).data
  ⟨cast (by simp_all) data.flatten⟩

/-- The `NDArray` counterpart of `Tensor.permuteTail`, acting directly on flat function data. -/
def NDArray.permuteTail (X : NDArray α s) (size : ℕ) :
    NDArray α (s.take (s.length - size) ++ (s.drop (s.length - size)).rotate (size ⊓ s.length - 1)) :=
  have hprod : (s.take (s.length - size) ++
      (s.drop (s.length - size)).rotate (size ⊓ s.length - 1)).prod =
      (s.take (s.length - size)).prod *
        ((s.drop (s.length - size)).rotate (size ⊓ s.length - 1)).prod := by
    simp [List.prod_append]
  ⟨cast (congrArg (fun n => Fin n → α) hprod.symm)
    (Function.flatten fun i =>
      (NDArray.rotate (X := ⟨Function.splitAt X.data (s.length - size) i⟩)
        (size ⊓ s.length - 1)).data)⟩

/--
[torch.permute](https://docs.pytorch.org/docs/stable/generated/torch.permute.html)
-/
def Tensor.permute (X : Tensor α s) (i : Fin s.length) (d : ℤ) : Tensor α (s.permute i d) :=
  match d with
  | .ofNat d =>
    match d with
    | 0 =>
      cast (by simp [EqPermute]) X
    | d + 1 =>
      if h : i.val = 0 then
        have := Permute.eq.AppendRotateTake___Drop.of.EqVal_0 h d.succ
        cast (by simp_all) (X.permuteHead (d + 2))
      else
        have := ProdPermute.eq.MulProd_ProdAppend i d.succ
        ⟨cast (by simp_all) ((X.data.splitAt i).map fun data => ((⟨data⟩ : Tensor α (s.drop i)).permuteHead (d + 2)).data).flatten⟩
  | .negSucc d =>
    if h : i.val = s.length - 1 then
      have := Permute__Neg.eq.AppendTake__RotateDrop.of.Val.eq.SubLength_1 h d.succ
      cast (by simp_all [NegSucc.eq.NegAdd_1]) (X.permuteTail (d + 2))
    else
      have h1 := ProdPermute__Neg.eq.MulProd_ProdDrop i d.succ
      have h2 : (d + 2) ⊓ (↑i + 1) - 1 = (d + 1) ⊓ ↑i := by omega
      ⟨cast (by simp_all [NegSucc.eq.NegCoeAdd_1]) ((⟨X.data.splitAt (i + 1)⟩ : Tensor (List.Vector α (s.drop (i + 1)).prod) (s.take (i + 1))).permuteTail (d + 2)).data.flatten⟩

/-- The `NDArray` counterpart of `Tensor.permute`, acting directly on flat function data. -/
def NDArray.permute (X : NDArray α s) (i : Fin s.length) (d : ℤ) : NDArray α (s.permute i d) :=
  match d with
  | .ofNat d =>
    match d with
    | 0 =>
      cast (by simp [EqPermute]) X
    | d + 1 =>
      if h : i.val = 0 then
        have := Permute.eq.AppendRotateTake___Drop.of.EqVal_0 h d.succ
        cast (by simp_all) (X.permuteHead (d + 2))
      else
        have := ProdPermute.eq.MulProd_ProdAppend i d.succ
        ⟨cast (by simp_all) (Function.flatten fun j =>
          (NDArray.permuteHead (s := s.drop i)
            (X := ⟨Function.splitAt X.data i j⟩) (d + 2)).data)⟩
  | .negSucc d =>
    if h : i.val = s.length - 1 then
      have := Permute__Neg.eq.AppendTake__RotateDrop.of.Val.eq.SubLength_1 h d.succ
      cast (by simp_all [NegSucc.eq.NegAdd_1]) (X.permuteTail (d + 2))
    else
      have h1 := ProdPermute__Neg.eq.MulProd_ProdDrop i d.succ
      have h2 : (d + 2) ⊓ (↑i + 1) - 1 = (d + 1) ⊓ ↑i := by omega
      let rows : NDArray (Fin (s.drop (i + 1)).prod → α) (s.take (i + 1)) :=
        ⟨Function.splitAt X.data (i + 1)⟩
      ⟨cast (by simp_all [NegSucc.eq.NegCoeAdd_1])
        (Function.flatten (NDArray.permuteTail rows (d + 2)).data)⟩

/--
[torch.transpose](https://docs.pytorch.org/docs/stable/generated/torch.transpose.html)
-/
def Tensor.transpose (X : Tensor α s) (i j : ℕ) : Tensor α (s.swap i j) :=
  if h_eq : i = j then
    cast (by simp_all [List.swap_self]) X
  else if h : i ≥ s.length ∨ j ≥ s.length then
    cast (by obtain hi | hj := h <;> simp_all) X
  else
    have h : i ⊔ j < s.length := by
      simp_all
    let args : ℕ × ℕ := if i > j then ⟨j, i⟩ else ⟨i, j⟩
    have h_ite : (args : ℕ × ℕ) = if i > j then ⟨j, i⟩ else ⟨i, j⟩ := rfl
    let ⟨i, j⟩ := args
    have h_lt := Lt.of.Prod.eq.IteGt.Ne h_eq h_ite
    have h : i ⊔ j < s.length := by
      simp_all [Max.of.Prod.eq.IteGt h_ite]
    have h_i : i < s.length := by
      simp_all
    have h_j : j < s.length := by
      simp_all
    let d := j - i
    have h_j' : j < (s.permute ⟨i, h_i⟩ (d - 1)).length := by
      simpa
    cast
      (by
        apply UFn.of.Eq (f := Tensor α)
        rw [Eq.symm (Swap.eq.PermutePermute.of.Lt.GtLength h_j h_lt)]
        rw [Swap.of.Prod.eq.IteGt h_ite]
      )
      ((X.permute ⟨i, h_i⟩ (d - 1)).permute ⟨j, h_j'⟩ (-d))

def Tensor.T (X : Tensor α s) : Tensor α (s.swap (s.length - 2) (s.length - 1)) :=
  X.transpose (s.length - 2) (s.length - 1)

/-- The `NDArray` counterpart of `Tensor.transpose`, acting directly on flat function data. -/
def NDArray.transpose (X : NDArray α s) (i j : ℕ) : NDArray α (s.swap i j) :=
  if h_eq : i = j then
    cast (by simp_all [List.swap_self]) X
  else if h : i ≥ s.length ∨ j ≥ s.length then
    cast (by obtain hi | hj := h <;> simp_all) X
  else
    have h : i ⊔ j < s.length := by
      simp_all
    let args : ℕ × ℕ := if i > j then ⟨j, i⟩ else ⟨i, j⟩
    have h_ite : (args : ℕ × ℕ) = if i > j then ⟨j, i⟩ else ⟨i, j⟩ := rfl
    let ⟨i, j⟩ := args
    have h_lt := Lt.of.Prod.eq.IteGt.Ne h_eq h_ite
    have h : i ⊔ j < s.length := by
      simp_all [Max.of.Prod.eq.IteGt h_ite]
    have h_i : i < s.length := by
      simp_all
    have h_j : j < s.length := by
      simp_all
    let d := j - i
    have h_j' : j < (s.permute ⟨i, h_i⟩ (d - 1)).length := by
      simpa
    cast
      (by
        apply UFn.of.Eq (f := NDArray α)
        rw [Eq.symm (Swap.eq.PermutePermute.of.Lt.GtLength h_j h_lt)]
        rw [Swap.of.Prod.eq.IteGt h_ite]
      )
      ((X.permute ⟨i, h_i⟩ (d - 1)).permute ⟨j, h_j'⟩ (-d))

def NDArray.T (X : NDArray α s) : NDArray α (s.swap (s.length - 2) (s.length - 1)) :=
  X.transpose (s.length - 2) (s.length - 1)

