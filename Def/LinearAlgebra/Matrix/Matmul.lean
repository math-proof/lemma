module

public import Lemma.List.Append.of.Eq
public import Lemma.List.AppendAppend.eq.Append_Append
public import Lemma.List.Drop.eq.ListGetS.of.GeLength_2
public import Lemma.List.Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0
public import Lemma.List.DropLast.eq.Take_SubLength_1
public import Lemma.List.EqAppendTake__ListGet.of.GeLength_2
public import Lemma.List.EraseIdx.eq.Append_Drop_Add_1
public import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx.of.LeLength
public import Lemma.List.ZipWith_Append.eq.AppendZipWithS
public import Lemma.List.ZipWith__Append.eq.AppendZipWithS
public import Instance.Data.Tensor.Tensor

@[expose] public section

open List Tensor


/--
[torch.matmul](https://docs.pytorch.org/docs/stable/generated/torch.matmul.html)

Mirrors [sympy.MatMul](https://github.com/sympy/sympy/blob/master/sympy/matrices/expressions/matmul.py).
-/
def Tensor.matmul [Mul α] [Add α] [Zero α] (X : Tensor α (s ++ [m, t])) (Y : Tensor α (s' ++ [t, k])) (h : s.length = s'.length) : Tensor α (List.broadcast_shape s s' ++ [m, k]) :=
  match s, s' with
  | [], [] =>
    bmm X Y
  | n :: s, n' :: s' =>
    have h : s.length = s'.length := by grind
    let X : Tensor α (n ⊔ n' :: s ++ [m, t]) := X.resize ⟨0, by grind⟩ (n ⊔ n')
    let Y : Tensor α (n ⊔ n' :: s' ++ [t, k]) := Y.resize ⟨0, by grind⟩ (n ⊔ n')
    cast
      (by
        congr
        simp [List.broadcast_shape]
        split_ifs
        repeat simp_all
      )
      (OfVector (List.Vector.map₂ (fun X Y => matmul X Y h) X.toVector Y.toVector))

/-- Same batched matrix product as `Tensor.matmul`, indexed by `Fin`. -/
def NDArray.matmul [Mul α] [Add α] [Zero α]
    (X : NDArray α (s ++ [m, t])) (Y : NDArray α (s' ++ [t, k]))
    (h : s.length = s'.length) :
    NDArray α (List.broadcast_shape s s' ++ [m, k]) :=
  match s, s' with
  | [], [] =>
    NDArray.bmm X Y
  | n :: s, n' :: s' =>
    have h : s.length = s'.length := by grind
    let X : NDArray α (n ⊔ n' :: s ++ [m, t]) := X.resize ⟨0, by grind⟩ (n ⊔ n')
    let Y : NDArray α (n ⊔ n' :: s' ++ [t, k]) := Y.resize ⟨0, by grind⟩ (n ⊔ n')
    cast
      (by
        congr
        simp [List.broadcast_shape]
        split_ifs
        repeat simp_all
      )
      (NDArray.OfVector (n := n ⊔ n') (fun i =>
        let Xi := X.get (Fin.cast (by simp [NDArray.length]) i)
        let Yi := Y.get (Fin.cast (by simp [NDArray.length]) i)
        NDArray.matmul Xi Yi h))

/--
[torch.tensordot](https://docs.pytorch.org/docs/stable/generated/torch.tensordot.html)
-/
def Tensor.tensordot [Mul α] [Add α] [Zero α] (X : Tensor α (s ++ [m, n])) (Y : Tensor α (s' ++ [n, k])) : Tensor α (List.broadcast_shape s s' ++ [m, k]) :=
  if h : s.length < s'.length then
    let X := X.reshape (s'.take (s'.length - s.length) ++ s ++ [m, n]) (by simp)
    cast (congrArg (Tensor α) (by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      .
        grind
      .
        grind
      .
        simp
        rw [Append_Append.eq.AppendAppend]
        apply Append.of.Eq
        rw [ZipWith_Append.eq.AppendZipWithS]
        apply Append.of.Eq
        simp
    ))
    (matmul X Y (by grind))
  else if h : s.length > s'.length then
    let Y := Y.reshape (s.take (s.length - s'.length) ++ s' ++ [n, k]) (by simp)
    cast (congrArg (Tensor α) (by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      .
        grind
      .
        grind
      .
        simp
        rw [Append_Append.eq.AppendAppend]
        apply Append.of.Eq
        rw [ZipWith__Append.eq.AppendZipWithS]
        apply Append.of.Eq
        simp
    ))
    (matmul X Y (by grind))
  else
    matmul X Y (by grind)

/-- Same tensor dot product as `Tensor.tensordot`, indexed by `Fin`. -/
def NDArray.tensordot [Mul α] [Add α] [Zero α]
    (X : NDArray α (s ++ [m, n]))
    (Y : NDArray α (s' ++ [n, k])) :
    NDArray α (List.broadcast_shape s s' ++ [m, k]) :=
  if h : s.length < s'.length then
    let X := X.reshape (s'.take (s'.length - s.length) ++ s ++ [m, n]) (by simp)
    cast (congrArg (NDArray α) (by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      .
        grind
      .
        grind
      .
        simp
        rw [Append_Append.eq.AppendAppend]
        apply Append.of.Eq
        rw [ZipWith_Append.eq.AppendZipWithS]
        apply Append.of.Eq
        simp
    ))
    (NDArray.matmul X Y (by grind))
  else if h : s.length > s'.length then
    let Y := Y.reshape (s.take (s.length - s'.length) ++ s' ++ [n, k]) (by simp)
    cast (congrArg (NDArray α) (by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      .
        grind
      .
        grind
      .
        simp
        rw [Append_Append.eq.AppendAppend]
        apply Append.of.Eq
        rw [ZipWith__Append.eq.AppendZipWithS]
        apply Append.of.Eq
        simp
    ))
    (NDArray.matmul X Y (by grind))
  else
    NDArray.matmul X Y (by grind)

/--
perform matrix multiplication between two tensors like
[torch.einsum](https://docs.pytorch.org/docs/stable/generated/torch.einsum.html)
if the batch dimensions are different, the shorter length is broadcasted to the longer one, eg:
- if A.shape = [1, 4, 5], B.shape = [9, 5, 6], then the result is :
  A.repeat 9 0 ⬝ᵥ B,  with shape of [9, 4, 6]
- if A.shape = [3, 4, 5], B.shape = [9, 5, 6], then the result is :
  A.repeat 3 0 ⬝ᵥ B,  with shape of [9, 4, 6]
- if A.shape = [2, 4, 5], B.shape = [9, 5, 6], then the result is :
  A.repeat 4 0 ++ (0 : Tensor α [1, 4, 5]) ⬝ᵥ B,  with shape of [9, 4, 6]
-- instance [Mul α] [Add α] [Zero α] : MatMul (Tensor α (batch_size ++ [m, k])) (Tensor α (batch_size ++ [k, n])) (Tensor α (batch_size ++ [m, n])) := ⟨dot⟩
-/
def Tensor.einsum [Mul α] [Add α] [Zero α] (X : Tensor α s) (Y : Tensor α s') : Tensor α (List.matmul_shape s s') :=
  if h_s : s.length = 0 then
    cast (by simp_all [List.matmul_shape]) (X.data[0]'(by simp_all) * Y)
  else if h_s' : s'.length = 0 then
    cast (by simp_all [List.matmul_shape]) (X * Y.data[0]'(by simp_all))
  else if h_s : s.length = 1 then
    match s with
    | [n] =>
      if h_s' : s'.length = 1 then
        match s' with
        | [n'] =>
          let X : Tensor α [n ⊔ n'] := X.resize ⟨0, by grind⟩ (n ⊔ n')
          let Y : Tensor α [n ⊔ n'] := Y.resize ⟨0, by grind⟩ (n ⊔ n')
          (X * Y).sum
      else
        have h_s' : s'.length ≥ 2 := by omega
        let batch_size' := s'.take (s'.length - 2)
        let n' := s'[s'.length - 2]
        let k' := s'[s'.length - 1]
        let X : Tensor α [n ⊔ n'] := X.resize ⟨0, by grind⟩ (n ⊔ n')
        let X := X.reshape ((batch_size' ++ [1, n ⊔ n'])) (by simp)
        let Y : Tensor α (batch_size' ++ [n', k']) := cast (by
          rw [← List.take_append_drop (s'.length - 2) s']
          rw [List.Drop.eq.ListGetS.of.GeLength_2 (by omega)]) Y
        let Y : Tensor α (batch_size' ++ [n ⊔ n', k']) := cast (congrArg (Tensor α) (by simp)) (Y.resize ⟨batch_size'.length, by grind⟩ (n ⊔ n'))
        cast
          (by
            congr
            simp [batch_size', k', List.matmul_shape]
            have h_s' : s' ≠ [] := by grind
            simp [h_s']
            rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
            simp [EraseIdx.eq.Append_Drop_Add_1]
            simp [show s'.length - 2 + 1 = s'.length - 1 by omega]
            rw [List.drop_eq_getElem_cons (by omega : s'.length - 1 < s'.length)]
            simp [show s'.length - 1 + 1 = s'.length by omega]
          )
          ((X.bmm Y).select ⟨s'.length - 2, by simp [batch_size']⟩ ⟨0, by grind⟩)
  else if h_s' : s'.length = 1 then
    match s' with
    | [n'] =>
      have h_s : s.length ≥ 2 := by omega
      let batch_size := s.take (s.length - 2)
      let k := s[s.length - 2]
      let n := s[s.length - 1]
      let X : Tensor α (batch_size ++ [k, n]) := cast (by
        rw [← List.take_append_drop (s.length - 2) s]
        rw [List.Drop.eq.ListGetS.of.GeLength_2 (by omega)]) X
      let X : Tensor α (batch_size ++ [k, n ⊔ n']) := cast (congrArg (Tensor α) (by simp)) (X.resize ⟨batch_size.length + 1, by grind⟩ (n ⊔ n'))
      let Y : Tensor α [n ⊔ n'] := Y.resize ⟨0, by grind⟩ (n ⊔ n')
      let Y := Y.reshape ((batch_size ++ [n ⊔ n', 1])) (by simp)
      cast
        (by
          congr
          simp [batch_size, k, List.matmul_shape]
          have h_s : s ≠ [] := by grind
          simp [h_s]
          have h_s : s.length ≠ 1 := by grind
          simp [h_s]
          rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
          simp [EraseIdx.eq.Append_Drop_Add_1]
          simp [show s.length - 1 - (s.length - 2) = 1 by omega]
          simp [show s.length - 2 + 1 = s.length - 1 by omega]
          rw [DropLast.eq.Take_SubLength_1]
        )
        ((X.bmm Y).select ⟨s.length - 1, by simp [batch_size]; omega⟩ ⟨0, by grind⟩)
  else
    have h_s : s.length ≥ 2 := by omega
    have h_s' : s'.length ≥ 2 := by omega
    let batch_size := s.take (s.length - 2)
    let batch_size' := s'.take (s'.length - 2)
    let m := s[s.length - 2]
    let n := s[s.length - 1]
    let n' := s'[s'.length - 2]
    let k := s'[s'.length - 1]
    let X : Tensor α (batch_size ++ [m, n]) := cast (by
      rw [← List.take_append_drop (s.length - 2) s]
      rw [List.Drop.eq.ListGetS.of.GeLength_2 (by omega)]) X
    let X : Tensor α (batch_size ++ [m, n ⊔ n']) := cast (congrArg (Tensor α) (by simp)) (X.resize ⟨batch_size.length + 1, by grind⟩ (n ⊔ n'))
    let Y : Tensor α (batch_size' ++ [n', k]) := cast (by
      rw [← List.take_append_drop (s'.length - 2) s']
      rw [List.Drop.eq.ListGetS.of.GeLength_2 (by omega)]) Y
    let Y : Tensor α (batch_size' ++ [n ⊔ n', k]) := cast (congrArg (Tensor α) (by simp)) (Y.resize ⟨batch_size'.length, by grind⟩ (n ⊔ n'))
    cast
      (by
        congr
        simp [batch_size, batch_size', m, k, List.matmul_shape, List.broadcast_shape]
        grind
      )
      (tensordot X Y)

/-- Same contraction as `Tensor.einsum`, indexed by `Fin`. -/
def NDArray.einsum [Mul α] [Add α] [Zero α] {s s' : List ℕ} (X : NDArray α s) (Y : NDArray α s') :
    NDArray α (List.matmul_shape s s') :=
  if h_s : s.length = 0 then
    cast (by simp_all [List.matmul_shape]) (X.data ⟨0, by simp_all⟩ * Y)
  else if h_s' : s'.length = 0 then
    cast (by simp_all [List.matmul_shape]) (X * Y.data ⟨0, by simp_all⟩)
  else if h_s : s.length = 1 then
    match s with
    | [n] =>
      if h_s' : s'.length = 1 then
        match s' with
        | [n'] =>
          let X : NDArray α [n ⊔ n'] := X.resize ⟨0, by grind⟩ (n ⊔ n')
          let Y : NDArray α [n ⊔ n'] := Y.resize ⟨0, by grind⟩ (n ⊔ n')
          (X * Y).sum
      else
        have h_s' : s'.length ≥ 2 := by omega
        let batch_size' := s'.take (s'.length - 2)
        let n' := s'[s'.length - 2]
        let k' := s'[s'.length - 1]
        let X : NDArray α [n ⊔ n'] := X.resize ⟨0, by grind⟩ (n ⊔ n')
        let X := X.reshape ((batch_size' ++ [1, n ⊔ n'])) (by simp)
        let Y : NDArray α (batch_size' ++ [n', k']) := cast (by
          rw [← List.take_append_drop (s'.length - 2) s']
          rw [List.Drop.eq.ListGetS.of.GeLength_2 (by omega)]) Y
        let Y : NDArray α (batch_size' ++ [n ⊔ n', k']) := cast (congrArg (NDArray α) (by simp)) (Y.resize ⟨batch_size'.length, by grind⟩ (n ⊔ n'))
        cast
          (by
            congr
            simp [batch_size', k', List.matmul_shape]
            have h_s' : s' ≠ [] := by grind
            simp [h_s']
            rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
            simp [EraseIdx.eq.Append_Drop_Add_1]
            simp [show s'.length - 2 + 1 = s'.length - 1 by omega]
            rw [List.drop_eq_getElem_cons (by omega : s'.length - 1 < s'.length)]
            simp [show s'.length - 1 + 1 = s'.length by omega]
          )
          ((X.bmm Y).select ⟨s'.length - 2, by simp [batch_size']⟩ ⟨0, by grind⟩)
  else if h_s' : s'.length = 1 then
    match s' with
    | [n'] =>
      have h_s : s.length ≥ 2 := by omega
      let batch_size := s.take (s.length - 2)
      let k := s[s.length - 2]
      let n := s[s.length - 1]
      let X : NDArray α (batch_size ++ [k, n]) := cast (by
        rw [← List.take_append_drop (s.length - 2) s]
        rw [List.Drop.eq.ListGetS.of.GeLength_2 (by omega)]) X
      let X : NDArray α (batch_size ++ [k, n ⊔ n']) := cast (congrArg (NDArray α) (by simp)) (X.resize ⟨batch_size.length + 1, by grind⟩ (n ⊔ n'))
      let Y : NDArray α [n ⊔ n'] := Y.resize ⟨0, by grind⟩ (n ⊔ n')
      let Y := Y.reshape ((batch_size ++ [n ⊔ n', 1])) (by simp)
      cast
        (by
          congr
          simp [batch_size, k, List.matmul_shape]
          have h_s : s ≠ [] := by grind
          simp [h_s]
          have h_s : s.length ≠ 1 := by grind
          simp [h_s]
          rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
          simp [EraseIdx.eq.Append_Drop_Add_1]
          simp [show s.length - 1 - (s.length - 2) = 1 by omega]
          simp [show s.length - 2 + 1 = s.length - 1 by omega]
          rw [DropLast.eq.Take_SubLength_1]
        )
        ((X.bmm Y).select ⟨s.length - 1, by simp [batch_size]; omega⟩ ⟨0, by grind⟩)
  else
    have h_s : s.length ≥ 2 := by omega
    have h_s' : s'.length ≥ 2 := by omega
    let batch_size := s.take (s.length - 2)
    let batch_size' := s'.take (s'.length - 2)
    let m := s[s.length - 2]
    let n := s[s.length - 1]
    let n' := s'[s'.length - 2]
    let k := s'[s'.length - 1]
    let X : NDArray α (batch_size ++ [m, n]) := cast (by
      rw [← List.take_append_drop (s.length - 2) s]
      rw [List.Drop.eq.ListGetS.of.GeLength_2 (by omega)]) X
    let X : NDArray α (batch_size ++ [m, n ⊔ n']) := cast (congrArg (NDArray α) (by simp)) (X.resize ⟨batch_size.length + 1, by grind⟩ (n ⊔ n'))
    let Y : NDArray α (batch_size' ++ [n', k]) := cast (by
      rw [← List.take_append_drop (s'.length - 2) s']
      rw [List.Drop.eq.ListGetS.of.GeLength_2 (by omega)]) Y
    let Y : NDArray α (batch_size' ++ [n ⊔ n', k]) := cast (congrArg (NDArray α) (by simp)) (Y.resize ⟨batch_size'.length, by grind⟩ (n ⊔ n'))
    cast
      (by
        congr
        simp [batch_size, batch_size', m, k, List.matmul_shape, List.broadcast_shape]
        grind
      )
      (NDArray.tensordot X Y)

