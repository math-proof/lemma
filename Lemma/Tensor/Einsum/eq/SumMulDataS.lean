import Lemma.Tensor.SEqResize_0.of.Eq_Get_0.GtLength_0
import Def.Tensor.Tensor_MatmulShape.Tensor
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool Tensor Vector


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X Y : Tensor α [n]) :
-- imply
  X.einsum Y = (X * Y).sum := by
-- proof
  unfold Tensor.einsum
  simp
  congr
  ·
    simp
  ·
    grind
  ·
    grind
  ·
    grind
  ·
    grind
  ·
    grind
  ·
    apply HEq.SEq
    apply SEqResize_0.of.Eq_Get_0.GtLength_0
    ·
      simp
    ·
      grind
  ·
    apply HEq.SEq
    apply SEqResize_0.of.Eq_Get_0.GtLength_0
    ·
      simp
    ·
      grind

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X Y : NDArray α [n]) :
-- imply
  X.einsum Y = (X * Y).sum := by
-- proof
  unfold NDArray.einsum
  simp
  congr
  ·
    simp
  ·
    grind
  ·
    grind
  ·
    grind
  ·
    grind
  ·
    grind
  ·
    apply HEq.SEq
    apply SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray
    ·
      simp
    ·
      grind
  ·
    apply HEq.SEq
    apply SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray
    ·
      simp
    ·
      grind

@[path]
private lemma resize
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α [n])
  (Y : Tensor α [n']) :
-- imply
  let n := n ⊔ n'
  let X' : Tensor α [n] := X.resize ⟨0, by grind⟩ n
  let Y' : Tensor α [n] := Y.resize ⟨0, by grind⟩ n
  X.einsum Y = (X' * Y').sum := by
-- proof
  unfold Tensor.einsum
  simp
  rfl

@[path]
private lemma ndarray_resize
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α [n])
  (Y : NDArray α [n']) :
-- imply
  let n := n ⊔ n'
  let X' : NDArray α [n] := X.resize ⟨0, by grind⟩ n
  let Y' : NDArray α [n] := Y.resize ⟨0, by grind⟩ n
  X.einsum Y = (X' * Y').sum := by
-- proof
  unfold NDArray.einsum
  simp
  rfl


-- created on 2026-01-05
-- updated on 2026-12-24
