module
public import Def.Tensor_Append.Tensor_AppendBroadcastShape.Tensor_Append
@[expose] public section
open List Tensor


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

/-- Contract the last left axis with the penultimate right axis (the only
axis for a vector). Shorter axes repeat in full copies, then pad with zero. -/
def Torch.Tensor.einsum.{u} {α : Type u} {s s' : List Nat} [Mul α] [Add α] [Zero α]
    (X : Torch.Tensor α s) (Y : Torch.Tensor α s') : Torch.Tensor α (List.matmul_shape s s') :=
  if hx : s = [] then by
    subst s
    exact ⟨fun i => X.data PUnit.unit * Y.data i⟩
  else if hy : s' = [] then by
    subst s'
    simpa [List.matmul_shape, hx] using
      (⟨fun i => X.data i * Y.data PUnit.unit⟩ : Torch.Tensor α s)
  else
    let resized : Torch.Tensor α (List.matmul_shape s s') :=
      let width := max (s.getLastD 0) (s'[s'.length - 2]?.getD 0)
      ⟨fun i => Torch.Tensor.matmul.contract X Y width
        (Torch.Tensor.matmul.coords.{u} (List.matmul_shape s s') i)⟩
    if h : s.length ≥ 2 ∧ s'.length ≥ 2 then by
      let A := s.take (s.length - 2)
      let B := s'.take (s'.length - 2)
      have split (t : List Nat) (ht : t.length ≥ 2) :
          t = t.take (t.length - 2) ++ [t[t.length - 2], t[t.length - 1]] := by
        rw [← List.Drop.eq.ListGetS.of.GeLength_2 ht, List.take_append_drop]
      exact if heq : s[s.length - 1] = s'[s'.length - 2] then by
        have ha := split s h.1
        have hb := split s' h.2
        rw [← heq] at hb
        simp only [List.matmul_shape, dite_eq_right (show s.length ≠ 0 by omega),
          dite_eq_right (show s'.length ≠ 0 by omega), dite_eq_right (show s.length ≠ 1 by omega),
          dite_eq_right (show s'.length ≠ 1 by omega)]
        exact Torch.Tensor.tensordot (s := A) (s' := B)
          (cast (congrArg (Torch.Tensor α) ha) X) (cast (congrArg (Torch.Tensor α) hb) Y)
      else resized
    else resized
